import Aggregate.Circuit.Proof.Fidelity.BuiltPlay
import Aggregate.Circuit.Proof.Fidelity.BuiltReg
import Aggregate.Circuit.Proof.Fidelity.OneMessageRead
import Aggregate.Circuit.Proof.Fidelity.OuterPart
import Aggregate.Circuit.Proof.Fidelity.PinnedSystem
import Aggregate.Circuit.Proof.Fidelity.ShownVerifier
import Aggregate.Circuit.Proof.Fidelity.Stack
import Aggregate.High.Proof.Keyed
import Aggregate.High.Statement.Circuit
open Aggregate.Iop.Fidelity.OneMessage Aggregate.Iop.Fidelity.OneMessagePinned Aggregate.Iop.Fidelity.Tie Aggregate.Iop.Fields Aggregate.Iop.Inner Aggregate.Iop.Inner.Tables Aggregate.Iop.InnerGame Aggregate.Iop.OneMessageInner

/-! # The circuit near category 3: its rows, its systems, registration and the statement -/

noncomputable section
namespace Aggregate.High
open Classical Finset Aggregate.Iop Aggregate.Iop.Oracle Aggregate.Iop.Fidelity Aggregate.Iop.Fidelity.Transcript
open Aggregate.Iop.Fidelity.OneMessage (System Admits head message atCom foldReader game wordAt)
open Aggregate.Iop.Fidelity.Shown (sorts input cut label Agrees input_val)
open Aggregate.Iop.Fidelity.Built (asked hashed cell saltOf rowsOf)
open Aggregate.Iop.Fidelity.PinsTie (Row classes doms)
open Aggregate.Iop.Fidelity.OneMessagePinned (rekey made kind)
open Aggregate.Iop.Fidelity.Tie (read mats addrOf layOf Terms Lay)
open Aggregate.Iop.Fields (K E2 E4)

/-! ## The rows of the circuit -/

theorem root_sound {K R α β : Type} [Field K] [Field R] [Algebra K R] {X : Model K R} {σ : ℕ → K} {D : Dims}
    {verify : (lanes com bits : List (Lc R)) → M R (Left R β)} {clear} {fold : _ → _ → _ → M R α}
    {Φ : _ → _ → _ → Left R β → Prop} {Ψ : _ → _ → _ → α → Prop}
    (hv : ∀ a b c, Spec X σ (verify a b c) (Φ a b c)) (hf : ∀ a b c, Spec X σ (fold a b c) (Ψ a b c)) :
    Spec X σ (Rec.root X.O D verify clear fold) fun r =>
      r.1.hashed.map (vk σ) = D.pre.map X.wd ++ (r.1.hashed.drop D.pre.length).map (vk σ) ∧
      (∀ i < 7, σ (stmt (9 + i)) = hashK X (fun i => σ (stmt (16 + i))) 0x1d (r.1.hashed.map (vk σ)) i) ∧
      r.1.bits.map (vk σ) = said σ D.payload D.words ∧
      Φ (lanesOf X.O D) (r.1.hashed.drop D.pre.length) r.1.bits r.1.left ∧
      (∀ i < 2064, vk σ ((clear r.1.left).getD (Rec.place i) []) = σ (stmt (D.payload + D.words + 27 + i))) ∧
      Ψ (const X.O 65535) ((List.range 7).map fun i => var X.O (stmt (2 + i))) r.1.left.claims r.2 := by
  refine (spec_eqK _ _).bind fun _ => (spec_hashIn _ _).bind fun h =>
    (spec_seq _ _ _ fun i _ => spec_eqK _ _).bind fun _ => (spec_seq _ _ _ fun _ _ => spec_hintK).bind fun bits =>
    (hv _ _ bits).bind fun o => (spec_each _ _ _ fun i _ => spec_eqK _ _).bind fun _ =>
    (spec_each _ _ _ fun i _ => spec_eqK _ _).bind fun _ => (hf _ _ _).bind fun a => spec_flush.bind fun _ =>
    .pure fun h1 _ ha hs hb ho hl hr hh _ => ⟨?_, fun i hi => ?_, ?_, ho, fun i hi => ?_, ha⟩
  · have t := List.forall₂_take D.pre.length hh.1
    rw [List.take_left' (by simp), List.forall₂_map_left_iff] at t
    conv_lhs => rw [← List.take_append_drop D.pre.length h.1, List.map_append]
    congr 1
    generalize List.take D.pre.length h.1 = w at t ⊢
    generalize D.pre = q at t ⊢
    induction t with
    | nil => rfl
    | cons a _ ih => rw [List.map_cons, List.map_cons, ih, a _ rfl, vk_eq (ev_const h1 _)]
  · have := forall_of hr i (List.mem_range.2 hi)
    rw [ev_var, hh.2.2 i hi] at this
    exact (algebraMap K R).injective this
  · exact (hold_said (by simpa using hl.length_eq.symm) fun i hi =>
      (forall_of hb i (List.mem_range.2 hi)).symm.trans (ev_var _)).vk
  · exact vk_eq ((forall_of hs i (List.mem_range.2 hi)).symm.trans (ev_var _))

/-! ## The four systems -/

theorem stacked_of {c} (hc : c ∈ pinnedClasses) {l L ly cz} (er : Tie.read l = some L) (cz' : cz = max 19 (c.1.n + 9))
    (h : Stack.listOk (Stack.wants c.2) ly c.1.n cz L = true) : L.stack = (ly.MU, ly.M, 4) ∧
    ∀ (Z : Statement) bm s, Z.M = c.2.rm Fields.β bm s → Top.Stacked Z ly.MU ly.M cz (Stack.keyOf L) := by
  simp only [Stack.listOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨hst, hcz⟩, h18⟩, codes⟩, -⟩ := h
  obtain ⟨s1, s2, s3, s4, s5, s6, s7⟩ := Stack.sizes c hc
  refine ⟨hst, fun Z bm s hZ => ⟨?_, fun a ha => ?_, fun ty hty sel hs x' _ y _ => ?_⟩⟩
  · have d : Z.data.rb 1 = c.2.lmc + 5 ∧ Z.data.cb 1 = c.2.lc ∧ Z.data.rb 2 = c.2.lc + 4 ∧
        Z.data.rb 3 = c.2.lc + 4 ∧ Z.data.cb 2 = Z.M.lv1 ∧ Z.data.cb 3 = 3 + c.2.le + 2 + 1 ∧ Z.M.lm = c.2.lm ∧
        Z.M.lv1 = c.2.lm + Nat.clog 2 (2 ^ (c.2.lr - c.2.lm + 1) + 8) := by
      simp only [Statement.data, Matrix.cons_val, hZ]
      exact ⟨rfl, rfl, rfl, rfl, trivial, rfl, rfl, rfl⟩
    obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8⟩ := d
    have e4 : Z.data.cb 4 = 9 ∧ Z.data.rb 4 = 11 := ⟨rfl, rfl⟩
    refine ⟨by omega, hcz, h18, by omega, by omega, by omega, by omega, fun k hk => ?_⟩
    obtain rfl | rfl | rfl : k = 2 ∨ k = 3 ∨ k = 4 := by omega
    all_goals constructor <;> omega
  · obtain ⟨ty, ht, ha⟩ := List.mem_flatMap.1 ha
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 ha
    obtain ⟨d, _, a, b, c, m1, m2⟩ := Tie.inside l L ty er e he
    rw [hst] at m1 m2
    exact ⟨List.mem_range.1 ht, a, b.trans_le (Nat.pow_le_pow_right two_pos m1),
      c.trans_le (Nat.pow_le_pow_right two_pos m2)⟩
  · obtain ⟨t1, t2⟩ := mem_Icc.1 hty
    rw [Stack.key_sum L (by omega)]
    exact Stack.code_eq er hZ s1 s3 s4 t1 t2
      (codes ty (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)) hs _ _

/-- The system with the field of the outer proof at 142 bits, which neither the relation nor the tables read. -/
def narrow (z : More.Pinned) (Ms : ℕ → Fin 4 → ℕ → ℕ → E4) (st : List K) : Sys K E2 E4 :=
  ⟨z.ly, 0, z.MU, z.M, z.lty, 0, Ms, p0L, p1L, Fields.β, st⟩

/-- The numbers of a byte. -/
structure Parts (b : ℕ) (x : Row) (v : List ℕ) (S : Stack) (z : More.Pinned) : Prop where
  mem : x ∈ classes
  key : v.length = 7 ∧ (∀ a ∈ v, a < 2 ^ 64) ∧ v = if x.c.n = 8 then Rec.high8.vk else Rec.high10.vk
  circuit : Rec.circuitOf b = some ⟨(rekey x v).c, 0, 1, 36 + 4 * (z.MU + z.M + 6), S⟩
  find : classes.find? (fun y => y.c.n = x.c.n) = some x
  outer : systems.lookup b = some (x.c.n, z)
  lay : ∀ Ms st, Rec.lays.lookup b = some (layOf (narrow z Ms st))
  stack : S = ⟨z.MU, z.M, 4⟩ ∧ z.lty = 4 ∧ z.MU = 20 ∧ (z.M = 18 ∨ z.M = 19) ∧ z.ly.sl = 12
  size : (x.c.n = 8 ∨ x.c.n = 10) ∧ x.pins.n = x.c.n ∧ x.c.coms = 1 + 7 * 2 ^ x.pins.capLog

theorem parts {b : ℕ} (hb : b ∈ bytes) : ∃ x v S z, Parts b x v S z := by
  simp only [bytes, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl
  · exact ⟨⟨Pins.c8, pins8, tabs8⟩, Rec.high8.vk, _, More.highs[0], .head _, ⟨rfl, by decide, rfl⟩,
      rfl, rfl, rfl, fun _ _ => rfl, ⟨rfl, rfl, rfl, by decide, rfl⟩, by decide, rfl, rfl⟩
  · exact ⟨⟨Pins.c8, pins8, tabs8⟩, Rec.high8.vk, _, More.highs[1], .head _, ⟨rfl, by decide, rfl⟩,
      rfl, rfl, rfl, fun _ _ => rfl, ⟨rfl, rfl, rfl, by decide, rfl⟩, by decide, rfl, rfl⟩
  · exact ⟨⟨Pins.c10, pins10, tabs10⟩, Rec.high10.vk, _, More.highs[2], .tail _ (.head _), ⟨rfl, by decide, rfl⟩,
      rfl, rfl, rfl, fun _ _ => rfl, ⟨rfl, rfl, rfl, by decide, rfl⟩, by decide, rfl, rfl⟩
  · exact ⟨⟨Pins.c10, pins10, tabs10⟩, Rec.high10.vk, _, More.highs[3], .tail _ (.head _), ⟨rfl, by decide, rfl⟩,
      rfl, rfl, rfl, fun _ _ => rfl, ⟨rfl, rfl, rfl, by decide, rfl⟩, by decide, rfl, rfl⟩

variable {F₀ : Fixed} {file : ℕ → List UInt8} {b x v S z}

/-- The system of these parts. -/
abbrev sysOf (F₀ : Fixed) (b x v S) (z : More.Pinned) (L : Terms) :=
  made (names F₀ b) ⟨(rekey x v).c, 0, 1, 36 + 4 * (z.MU + z.M + 6), S⟩ (rekey x v) L

theorem Parts.below (h : Parts b x v S z) {L} (hL : Tie.read (file b) = some L) :
    High.below F₀ file b = some (sysOf F₀ b x v S z L) := by
  have := h.find
  simp only [High.below, h.circuit, Option.bind_some, this, hL, Option.map_some]
  rfl

theorem Parts.tables (h : Parts b x v S z) {c} (hc : c ∈ pinnedClasses)
    (ht : stackTest (Stack.wants c.2) c.1.n b (file b) = true) : ∃ L, Tie.read (file b) = some L ∧
      L.stack = (z.MU, z.M, 4) ∧ (sysOf F₀ b x v S z L).Forced := by
  unfold stackTest at ht
  rw [h.lay 0 [], h.circuit] at ht
  cases hL : Tie.read (file b) with
  | none => rw [hL] at ht; cases ht
  | some L =>
    simp only [hL, Bool.and_eq_true, decide_eq_true_eq] at ht
    have hn : x.c.n = c.1.n := ht.1.1.1
    obtain ⟨a, s⟩ := stacked_of hc hL (by rw [← hn]; rfl) ht.2
    obtain ⟨rfl, -⟩ := h.stack
    rw [Pinned.class_of h.mem hc (hn.symm.trans h.size.2.1.symm)] at s
    exact ⟨L, rfl, a, forced_key h.mem h.key.1 h.key.2.1 rfl s⟩

theorem member (hT : Tabled F₀ file) {y} (hy : y ∈ belows F₀ file) : ∃ b ∈ bytes, ∃ x v S z L, Parts b x v S z ∧
    y = sysOf F₀ b x v S z L ∧ below F₀ file b = some y ∧ y.Forced := by
  obtain ⟨b, hb, e⟩ := List.mem_filterMap.1 hy
  obtain ⟨x, v, S, z, h⟩ := parts hb
  obtain ⟨c, hc, ht⟩ := hT.1 b hb
  obtain ⟨L, hL, -, f⟩ := h.tables (F₀ := F₀) hc ht
  obtain rfl := Option.some.inj (e.symm.trans (h.below hL))
  exact ⟨b, hb, x, v, S, z, L, h, rfl, e, f⟩

theorem ok (hT : Tabled F₀ file) : Ok (belows F₀ file) doms := by
  refine ⟨fun y hy => ?_, fun y hy y' hy' e => ?_, fun y hy y' hy' st a a' => ?_, PinsTie.apart_all.1⟩
  · obtain ⟨b, -, x, v, S, z, L, h, rfl, -, f⟩ := member hT hy
    obtain ⟨rfl, -, m1, m2, -⟩ := h.stack
    have cz : All.Circuit.cz ⟨(rekey x v).c, 0, 1, 36 + 4 * (z.MU + z.M + 6), ⟨z.MU, z.M, 4⟩⟩ = 19 := by
      show max 19 (x.c.n + 9) = 19
      have := h.size.1; omega
    exact ⟨⟨List.mem_cons_self, cz.trans_le (by show 19 ≤ z.MU; omega), by show 18 ≤ z.M; omega, fun k hk =>
      (@mem_filter _ _ (fun a => (ClaimFold.zOf z.MU z.M _ a).decidableEqNone) _ _).2 ⟨mem_univ _, hk⟩⟩,
      (congrArg (· + 24) cz).trans_le (by norm_num), h.size.2.1.symm, fair_key h.mem h.key.1, f⟩
  · obtain ⟨b, hb, x, v, S, z, L, -, rfl, e₁, -⟩ := member hT hy
    obtain ⟨b', hb', x', v', S', z', L', -, rfl, e₂, -⟩ := member hT hy'
    obtain rfl : b = b' := hT.2 hb hb' e
    exact congrArg System.pinned (Option.some.inj (e₁.symm.trans e₂))
  · obtain ⟨b, -, x, v, S, z, L, h, rfl, -, -⟩ := member hT hy
    obtain ⟨b', -, x', v', S', z', L', h', rfl, -, -⟩ := member hT hy'
    have e := Option.some.inj ((first_key h.key.1 a).symm.trans (first_key h'.key.1 a'))
    have k := h.key.2.2
    have k' := h'.key.2.2
    have n : x.c.n = x'.c.n := by
      rcases h.size.1 with p | p <;> rcases h'.size.1 with p' | p' <;> first | omega | skip
      all_goals
        rw [k, k', p, p'] at e
        exact absurd (Shown.word_inj (by decide) (by decide) e) (by decide)
    obtain rfl : x = x' := Option.some.inj (h.find.symm.trans (n ▸ h'.find))
    obtain rfl : v = v' := k.trans k'.symm
    exact (rfl : kind (rekey x v) = kind (rekey x v))

/-! ## Registration -/

theorem words_key {β : Type} {ys : List (OneMessage.System β)} {y : OneMessage.System β} {D : Compressed.DB Input sorts.Val}
    (ok : Ok ys doms) (hy : y ∈ ys) {T : Built.Tree} (hx : T.x ∈ classes) (hk : y.kind = kind (rekey T.x v))
    (hA : ∀ c ∈ T.cells limbs, Agrees limbs D c) {st : Start sorts} (ha : Admits y.kind st)
    (hs : st.salt = T.salt) {n : ℕ} (hc : T.descriptor limbs n =
      y.kind.pre.map Fields.word ++ cut (y.kind.words 0 st.msg) (atCom y.kind) y.kind.coms) :
    (Events.Hashed (game ys doms) D (.first st) fun p =>
      if (game ys doms).isCom st p then some (T.word limbs p) else none) ∧
    IsC0 wordAt (OneMessageInner.wide (head y.kind st) [] T.rows)
      ((OneMessageInner.reading (innerReader ys doms)).rows st (fun p => {T.word limbs p}) 0) := by
  have hkind := kindOf_eq ok hy ha
  have hhead := (head_eq (d := doms) hkind).1
  have hp : (head y.kind st).pins = T.x.pins := by rw [hk]; rfl
  obtain ⟨ts, e₀⟩ : ∃ r, trees (innerReader ys doms).labels (OneMessageInner.wide (head y.kind st) [] 0) =
      T.shape :: r := by
    refine ⟨(trees (innerReader ys doms).labels (OneMessageInner.wide (head y.kind st) [] 0)).tail, ?_⟩
    rw [trees, show (OneMessageInner.wide (head y.kind st) [] 0).pins = T.x.pins from hp]
    rfl
  have htrees : (OneMessageInner.reading (innerReader ys doms)).trees st = T.shape :: ts := by
    simp only [OneMessageInner.reading, hhead, Option.elim_some, e₀]
  have hadm : (OneMessageInner.reading (innerReader ys doms)).admits st := by
    simp [OneMessageInner.reading, hhead]
  have spr : Shown.Spread (T.shape :: ts) _ := e₀ ▸ Shown.spread _ _
  have hcoms : y.kind.coms = 1 + 7 * 2 ^ T.x.pins.capLog := by rw [hk]; rfl
  have hpre : y.kind.pre = T.x.c.descPre := by rw [hk]; rfl
  rw [hpre, hcoms] at hc
  refine ⟨Built.hashed_any (ts := ts) hx rfl (fun _ => rfl) (fun _ => rfl)
    (fun p => (if_pos hadm).trans (htrees ▸ rfl))
    (fun p => ⟨fun h => htrees ▸ h.2, fun h => ⟨hadm, htrees ▸ h⟩⟩) (fun e he => ?_) hA hs, ?_⟩
  · have le : 0 + 2 ^ T.x.pins.capLog ≤ WalkGame.entries (T.shape :: ts) 0 :=
      spr.entries_le (j := 0) (t := T.shape) rfl
    show (if (OneMessageInner.reading (innerReader ys doms)).admits st then List.take
      (WalkGame.entries ((OneMessageInner.reading (innerReader ys doms)).trees st) 0)
      ((innerReader ys doms).caps st 0 st.msg) else [])[e]? = _
    rw [if_pos hadm, htrees, List.getElem?_take_of_lt (by omega)]
    simp only [innerReader, hkind, Option.elim_some, if_true, hcoms, Built.cap_of hx (congrArg input hc)]
    exact List.getElem?_append_left (by
      simp only [Shown.digests, List.length_map, List.length_range, Built.cap_length]; omega)
  · rw [show wordAt = wordOfCell (Shown.foldReader ([] : List (Shown.System Unit))) by
      funext w i; rw [Shown.wordOfCell_eq]; rfl]
    refine Built.isC0_any [] hx spr hp rfl fun i ⟨p, hl⟩ => ?_
    have h : ∃ ws p, WalkGame.locate ((OneMessageInner.reading (innerReader ys doms)).trees st) p =
        some (0, [], i) ∧ ws ∈ ({T.word limbs p} : Set sorts.Ws) := ⟨_, p, htrees ▸ hl, rfl⟩
    rw [WalkGame.Reading.rows, dif_pos h]
    obtain ⟨q, hq, e⟩ := h.choose_spec
    exact ⟨q, htrees ▸ hq, e⟩

theorem Parts.tree (h : Parts b x v S z) {ks ps σ} (hn : x.c.n = places ks.length) : (High.tree ks ps σ).x = x := by
  have := h.find
  simp only [High.tree, ← hn, this, Option.getD_some]

theorem tree_mem (ks ps σ) : (tree ks ps σ).x ∈ classes := by
  unfold tree
  cases h : classes.find? fun x => x.c.n = places ks.length with
  | none => exact List.mem_cons_self
  | some x => exact List.mem_of_find?_eq_some h

theorem regCells_length (ks ps σ) : (regCells ks ps σ).length ≤ 6000001 :=
  Nat.succ_le_succ (Built.cells_length _ _ (tree_mem ks ps σ))

theorem descriptor_short (ks ps σ) : (descriptor ks ps σ).length < 2 ^ 24 := by
  have c := Built.cap_length (tree ks ps σ)
  obtain ⟨a, -, d⟩ := Built.capLog_of (tree_mem ks ps σ)
  unfold Built.Tree.cap at c
  simp only [descriptor, Built.Tree.descriptor, List.length_append, List.length_map, List.length_cons, c, d]
  rcases a with a | a <;> rw [a] <;> norm_num

theorem reg_agrees (T l σ more) : ∀ c ∈ regCells (keys l) (pairs T l) σ, Agrees limbs (asked limbs (calls T l σ more)) c :=
  fun c hc => Built.agrees_asked (by
    rw [calls, List.take_append, List.take_of_length_le ((regCells_length ..).trans (by norm_num))]
    exact List.mem_append_left _ hc)

end Aggregate.High
