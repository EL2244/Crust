import Aggregate.Circuit.Proof.Fidelity.Fold
import Aggregate.Circuit.Proof.Fidelity.OneMessageFold
import Aggregate.Circuit.Proof.Fidelity.OuterPartPins
import Aggregate.High.Proof.Parts
open Aggregate.Iop.ClaimFold Aggregate.Iop.Fidelity Aggregate.Iop.Fidelity.OneMessage Aggregate.Iop.Fidelity.Tie Aggregate.Iop.Fields Aggregate.Iop.KeyLists Aggregate.Iop.MessageClaim Aggregate.Iop.OneMessageFold Aggregate.Reader

/-! # What the outer circuit near category 3 forces -/

noncomputable section
namespace Aggregate.High
open Classical Finset Aggregate.Iop Aggregate.Iop.Oracle Aggregate.Iop.Fidelity Aggregate.Iop.Fidelity.Transcript Aggregate.Iop.Placement
open Aggregate.Iop.Fidelity.OneMessage (System Admits head message atCom foldReader game)
open Aggregate.Iop.Fidelity.Shown (sorts input cut label Agrees input_val Lists wide unit)
open Aggregate.Iop.Fidelity.Built (asked hashed cell saltOf rowsOf ShortLog ShortPath)
open Aggregate.Iop.Fidelity.PinsTie (Row classes doms)
open Aggregate.Iop.Fidelity.OneMessagePinned (rekey made kind)
open Aggregate.Iop.Fidelity.Tie (read mats addrOf layOf)
open Aggregate.Iop.KeyLists (bitWords wd)
open Aggregate.Iop.Fields (K E4)

/-! ## The statement, word by word -/

theorem build_reads (F : Fixed) (T l σ) : (∀ i : Fin 7, (build F T l σ).at (1 + i) = F.root (keys l) (pairs T l) σ i) ∧
    inK (KeyLists.saltOf (build F T l σ)) = List.ofFn (Built.saltOf σ) ∧ (l.length ≤ 1024 → listSize (build F T l σ) = l.length) := by
  have h7 : (wordsOf (List.ofFn σ)).length = 7 := by
    rw [wordsOf, List.length_map]; exact chunks8_length 56 _ List.length_ofFn
  have at' : ∀ (w : List Word) i, i < 15 → (Reader.cut w).at i = w.getD i 0 := fun w i hi => by
    simp only [CompileOuter.Words.«at», Reader.cut, List.getD_eq_getElem?_getD]
    rw [List.getElem?_take_of_lt (hi.trans (by decide))]
  refine ⟨fun i => ?_, List.ext_getElem (by simp [inK, KeyLists.saltOf]) fun i h1 h2 => ?_, fun hl => ?_⟩
  · have := i.2
    rw [build, at' _ _ (by omega), List.getD_append _ _ _ _ (by simp [-List.ofFn_succ, h7]; omega),
      List.getD_append _ _ _ _ (by simp; omega), Nat.add_comm 1, List.getD_cons_succ, List.getD_eq_getElem _ _ (by simp),
      List.getElem_ofFn]
  · have hi : i < 7 := by simpa using h2
    simp only [inK, KeyLists.saltOf, List.getElem_map, List.getElem_range, List.getElem_ofFn, Built.saltOf]
    rw [build, at' _ _ (by omega), List.getD_append _ _ _ _ (by simp [-List.ofFn_succ, h7]; omega),
      List.getD_append_right _ _ _ _ (by simp), show 8 + i - _ = i by simp, wordsOf]
    exact congrArg (fun w => Fields.word (cleared i w).val) (List.getD_map _ _ BitVec.toFin)
  · rw [listSize, build, at' _ _ (by omega)]
    simp only [List.cons_append, List.getD_cons_zero, KeyLists.wd, Fin.val_ofNat]
    split_ifs <;> omega

theorem acc_length (x : Claim) (z : More.Pinned) : (x.acc z).length = 4 * (z.MU + z.M + 6) + 4 := by
  have t : ∀ {ι : Type} (l : List ι) (f : ι → List Word), (∀ k, (f k).length = 4) →
      (l.flatMap f).length = 4 * l.length := fun l f h => by
    induction l with
    | nil => rfl
    | cons a l ih => rw [List.flatMap_cons, List.length_append, h, ih, List.length_cons]; ring
  rw [Claim.acc, List.length_append, t _ _ fun k => by split <;> simp]
  simp

theorem reads (F : Fixed) (x : Claim) (z : More.Pinned) {σ : ℕ → K} (hz : z.MU + z.M ≤ 39) (hw : 2236 ≤ x.words.length)
    (m : ∀ i < 2 ^ 12, σ (stmt i) = (inK (x.statement F z)).getD i 0) :
    let p := 36 + 4 * (z.MU + z.M + 6); let n := 2 ^ places (listSize x.shown) / 64
    said σ 2 7 = inK (List.ofFn (F.key x.cls)) ∧ said σ 9 7 = inK ((List.range 7).map fun i => x.shown.at (1 + i)) ∧
    said σ 16 7 = inK (KeyLists.saltOf x.shown) ∧ said σ 32 (4 * (z.MU + z.M + 6) + 4) = inK (x.acc z) ∧
    said σ p n = inK (bitWords x.signers n) ∧ said σ (p + n) 27 = OneMessage.words x.msg ∧
    said σ (p + n + 27) 2064 = inK x.digestWords := by
  intro p n
  have n16 : n ≤ 16 := by simp only [n, places]; split_ifs <;> norm_num
  have em : inK ((selWords x.msg).map BitVec.toFin) = OneMessage.words x.msg := by rw [inK, OneMessage.words, List.map_map]; rfl
  have lm : ((selWords x.msg).map BitVec.toFin).length = 27 := by
    have := length_words x.msg; rwa [← em, inK, List.length_map] at this
  have la := acc_length x z
  have lb : (bitWords x.signers n).length = n := by simp [bitWords]
  have ld : x.digestWords.length = 2064 := by rw [Claim.digestWords, List.length_take]; omega
  have ls : (KeyLists.saltOf x.shown).length = 7 := by simp [KeyLists.saltOf]
  have lk : (List.ofFn (F.key x.cls)).length = 7 := by simp
  have lr : ((List.range 7).map fun i => x.shown.at (1 + i)).length = 7 := by simp
  rw [← em]
  unfold Claim.statement at m
  change ∀ i < 2 ^ 12, σ (stmt i) = (inK (_ ++ bitWords x.signers n ++ _ ++ _)).getD i 0 at m
  generalize List.ofFn (F.key x.cls) = ky at *
  generalize ((List.range 7).map fun i => x.shown.at (1 + i)) = rt at *
  generalize KeyLists.saltOf x.shown = sa at *
  generalize x.acc z = ac at *
  generalize bitWords x.signers n = bw at *
  generalize (selWords x.msg).map BitVec.toFin = mw at *
  generalize x.digestWords = dw at *
  obtain ⟨zs, hz', lz⟩ : ∃ zs, zs = List.replicate 9 (0 : Word) ∧ zs.length = 9 := ⟨_, rfl, List.length_replicate⟩
  rw [← hz'] at m
  have read : ∀ u v w : List Word, [1, 65535] ++ ky ++ rt ++ sa ++ zs ++ ac ++ bw ++ mw ++ dw = u ++ v ++ w →
      ∀ a k, u.length = a → v.length = k → said σ a k = inK v := fun u v w h a k ha hk =>
    said_of (u := inK u) (w := inK w) (by rw [h]; simp [inK])
      (by simp only [inK, List.length_map, List.length_append, List.length_cons, List.length_nil]; omega) m
      (by simpa [inK] using ha) (by simpa [inK] using hk)
  refine ⟨read [1, 65535] ky (rt ++ sa ++ zs ++ ac ++ bw ++ mw ++ dw) ?_ _ _ rfl lk,
    read ([1, 65535] ++ ky) rt (sa ++ zs ++ ac ++ bw ++ mw ++ dw) ?_ _ _ ?_ lr,
    read ([1, 65535] ++ ky ++ rt) sa (zs ++ ac ++ bw ++ mw ++ dw) ?_ _ _ ?_ ls,
    read ([1, 65535] ++ ky ++ rt ++ sa ++ zs) ac (bw ++ mw ++ dw) ?_ _ _ ?_ la,
    read ([1, 65535] ++ ky ++ rt ++ sa ++ zs ++ ac) bw (mw ++ dw) ?_ _ _ ?_ lb,
    read ([1, 65535] ++ ky ++ rt ++ sa ++ zs ++ ac ++ bw) mw dw rfl _ _ ?_ lm,
    read ([1, 65535] ++ ky ++ rt ++ sa ++ zs ++ ac ++ bw ++ mw) dw [] (List.append_nil _).symm _ _ ?_ ld⟩
  all_goals first
    | simp only [List.append_assoc]; done
    | (simp only [List.length_append, List.length_cons, List.length_nil]; omega)

theorem said_at {σ : ℕ → K} {a n l} (h : said σ a n = inK l) {i} (hi : i < n) :
    σ (stmt (a + i)) = Fields.word (l.getD i 0).val := by
  rw [← getD_word, ← inK, ← h, said, List.getD_eq_getElem _ _ (by simpa using hi)]
  simp

/-! ## The native runs -/

/-- What the outer relation gives the runs `n` under the salt `s`, with the values `L` of the inner proof's claims. -/
structure Gives (n : Native) (s : sorts.Salt) (o : Sub) (root : List K) (L : InnerClaims E4) : Prop where
  salt : ∀ i < 7, n.σ (stmt (16 + i)) = Shown.wide s i
  hashed : n.held.hashed.map (vk n.σ) =
    n.y.kind.pre.map Fields.word ++ (n.held.hashed.drop n.y.kind.pre.length).map (vk n.σ)
  root : ∀ i < 7, root.getD i 0 = hashK limbs (fun i => n.σ (stmt (16 + i))) 0x1d (n.held.hashed.map (vk n.σ)) i
  forces : OneMessage.Forces limbs n.y.kind.cls n.y.kind.clearAt n.y.kind.steps n.y.pinned.MU n.y.pinned.M n.y.pinned.Cz
    n.y.pinned.key (fun i => n.σ (stmt (16 + i))) o.msg ((n.held.hashed.drop n.y.kind.pre.length).map (vk n.σ))
    (n.held.bits.map (vk n.σ)) { n.run with left := L }
  signers : n.y.kind.cls.indices (n.held.bits.map (vk n.σ)) = o.seen.signers
  value : o.seen.value = shownPart fun k x =>
    (n.y.kind.clearAt k x).elim 0 fun a => BitVec.ofNat 64 (Ran.num (n.run.clear.getD a 0))
  folds : Fold.Folds limbs embAlg n.y.pinned.MU n.y.pinned.M n.y.pinned.Cz n.y.pinned.S (fun i => n.σ (stmt (16 + i)))
    (Fields.word 65535) (List.ofFn n.y.pinned.name) (Fold.P ⟨n.y.pinned, fun _ => L⟩)
    (Fold.v ⟨n.y.pinned, fun _ => L⟩) (Fold.acc limbs embAlg n.σ _) (view limbs n.σ n.last)
  acc : ClaimFold.Holds (entrySum n.y.pinned.MU n.y.pinned.M n.y.pinned.key) (Fold.acc limbs embAlg n.σ _)
  one : n.y.pinned.k = 1
  short : n.held.hashed.length < 2 ^ 24 ∧ ShortLog n.run.last ∧ ShortLog (view limbs n.σ n.last) ∧
    n.run.opened.length ≤ 512 ∧ ∀ q ∈ n.run.opened, ShortPath q.row q.kids

variable {F₀ : Fixed} {file : ℕ → List UInt8} {P : ℕ → Tie.Cert}

theorem mem_bytes {b y} (h : systems.lookup b = some y) : b ∈ bytes := by
  obtain ⟨l₁, l₂, e, -⟩ := List.lookup_eq_some_iff.1 h
  rw [show bytes = systems.map Prod.fst from rfl, e]; simp

theorem value_of {cl : Claim} {σ : ℕ → K} {cw : List (Fidelity.Lc Q)} {a} (r7 : said σ a 2064 = inK cl.digestWords)
    (s5 : ∀ i < 2064, vk σ (cw.getD (Rec.place i) []) = σ (stmt (a + i))) : cl.value = shownPart fun k x =>
      (Top.clearAt k x).elim 0 fun a => BitVec.ofNat 64 (Ran.num ((cw.map (vk σ)).getD a 0)) := by
  have key : ∀ j < 2064, BitVec.ofNat 64 (Ran.num ((cw.map (vk σ)).getD (Rec.place j) 0)) =
      .ofFin (cl.digestWords.getD j 0) := fun j hj => by
    rw [getD_vk, s5 j hj, said_at r7 hj, Shown.num_word (Fin.is_lt _)]
    exact BitVec.eq_of_toNat_eq (Nat.mod_eq_of_lt (Fin.is_lt _))
  suffices h : ∀ k < 16, cl.block k = fun i => if 144 ≤ i ∧ i < 240 ∨ 352 ≤ i ∧ i < 400 ∧ k < 11 then
      (Top.clearAt k i).elim 0 fun a => BitVec.ofNat 64 (Ran.num ((cw.map (vk σ)).getD a 0)) else 0 by
    simp only [Claim.value, valueOf, shownPart, fun v : ℕ => h (v % 16) (Nat.mod_lt _ (by norm_num))]
  intro k k16
  funext i
  unfold Claim.block Top.clearAt
  by_cases c1 : 144 ≤ i ∧ i < 240
  · rw [if_pos c1, if_pos (.inl c1), if_pos (mem_Icc.2 (by omega)), ← key _ (by omega), Rec.place, if_pos (by omega)]
    exact congrArg (fun a => BitVec.ofNat 64 (Ran.num (List.getD _ a 0))) (by omega)
  · by_cases c2 : 352 ≤ i ∧ i < 400 ∧ k < 11
    · rw [if_neg c1, if_pos c2, if_pos (.inr c2), if_neg (by rw [mem_Icc]; omega),
        if_pos ⟨mem_Icc.2 (by omega), c2.2.2⟩, ← key _ (by omega), Rec.place, if_neg (by omega)]
      exact congrArg (fun a => BitVec.ofNat 64 (Ran.num (List.getD _ a 0))) (by omega)
    · rw [if_neg c1, if_neg c2, if_neg (not_or.2 ⟨c1, c2⟩)]; rfl

theorem mstar_narrow (z : More.Pinned) (Ms st p) : (narrow z Ms st).tab p = (z.system 0 Ms st).sys.tab p := by
  simp only [Sys.tab, narrow, More.Pinned.system, More.System.sys]
theorem witness_field {K E E' F : Type} [Field K] [Algebra (ZMod 2) K] [Field E] [Field E'] [Field F] [Algebra E F]
    [Algebra E' F] [Algebra K F] {ly g g' a b c d Ms p q p' q' β st w}
    (h : (⟨ly, g, a, b, c, d, Ms, p, q, β, st⟩ : Sys K E F).Witness w) :
    (⟨ly, g', a, b, c, d, Ms, p', q', β, st⟩ : Sys K E' F).Witness w := h
theorem witness_narrow {z : More.Pinned} {Ms st w} (h : (z.system 0 Ms st).sys.Witness w) : (narrow z Ms st).Witness w :=
  witness_field h
theorem recording_eq {R : Type} [Add R] [Mul R] (O : Ops R) (lb) {b c} (h : Rec.circuitOf b = some c) :
    Rec.recording O lb b = (Rec.whole O lb c {}).2 := by rw [Rec.recording, h, Option.elim_some]

theorem acc_of {F : Fixed} {cl : Claim} {z : More.Pinned} {σ : ℕ → K} {l L} (hL : Tie.read l = some L) (ms : F.Ms cl.cls = mats L)
    (stack : L.stack = (z.MU, z.M, 4)) (z4 : z.lty = 4) (r4 : said σ 32 (4 * (z.MU + z.M + 6) + 4) = inK (cl.acc z))
    (hacc : cl.AccTrue F z) :
    ClaimFold.Holds (entrySum z.MU z.M (Stack.keyOf L)) (Fold.acc limbs embAlg σ (z.MU + z.M + 6)) := by
  have el : ∀ i ≤ z.MU + z.M + 6, Fold.el limbs embAlg ((List.range 4).map fun l => σ (stmt (32 + 4 * i + l))) =
      e4 fun l => (cl.acc z).getD (4 * i + l) 0 := fun i hi => by
    rw [List.map_congr_left fun l hl => (congrArg (fun a => σ (stmt a)) (Nat.add_assoc ..)).trans
      (said_at r4 (by have := List.mem_range.1 hl; omega))]
    exact Shown.End.el_words limbs.U fun l => ((cl.acc z).getD (4 * i + l) 0).val
  obtain ⟨p, hp⟩ : ∃ p : ℕ → E4, p = fun k => e4 fun l => (cl.acc z).getD (4 * (z.MU + z.M + 6 - 1 - k) + l) 0 := ⟨_, rfl⟩
  have e1 : (Fold.acc limbs embAlg σ (z.MU + z.M + 6)).1 = fun k : Fin (z.MU + z.M + 6) => p k := by
    funext k
    rw [hp]
    exact el _ (by omega)
  have e2 : (Fold.acc limbs embAlg σ (z.MU + z.M + 6)).2 = _ := el _ le_rfl
  have sum : (narrow z (mats L) (inK (cl.statement F z))).tab p = entrySum z.MU z.M (Stack.keyOf L) fun i => p i :=
    Stack.key_stmt _ L _ p hL rfl stack z4
  unfold ClaimFold.Holds
  rw [e1, e2, ← sum, mstar_narrow, ← ms, hp]
  exact hacc

theorem folds_of {y : Pinned sorts E4} (h1 : y.k = 1) {σ : ℕ → K} {cs : List (Fidelity.Claim Q)} {L a lv kk out m}
    (five : cs.map (fun x => (x.1.map (Walk.val embAlg σ), Walk.val embAlg σ x.2)) = (List.range 5).map fun i =>
      let c := claim y.MU y.M y.Cz y.ln 0 L i; (List.ofFn c.1, c.2))
    (hf : Fold.Folds limbs embAlg y.MU y.M y.Cz y.S a lv kk
      (fun (j : Fin cs.length) (k : Fin (y.MU + y.M + 6)) => Walk.val embAlg σ (cs[j].1.getD k []))
      (fun j => Walk.val embAlg σ cs[j].2) out m) :
    Fold.Folds limbs embAlg y.MU y.M y.Cz y.S a lv kk (Fold.P ⟨y, fun _ => L⟩) (Fold.v ⟨y, fun _ => L⟩) out m := by
  have l5 : cs.length = 5 * y.k := by simpa [h1] using congrArg List.length five
  refine folds_cast l5 (fun j => ?_) hf
  have hj : j.val < 5 := by have := j.2; rw [h1] at l5; omega
  have b := congrArg (·[j.val]?) five
  simp only [List.getElem?_map, List.getElem?_range hj, Option.map_some, List.getElem?_eq_getElem j.2] at b
  obtain ⟨b1, b2⟩ := Prod.mk.inj (Option.some.inj b)
  simp only [Fold.P, Fold.v, Fin.val_cast, Nat.div_eq_of_lt hj, Nat.mod_eq_of_lt hj]
  refine ⟨funext fun a => ?_, b2⟩
  have := congrArg (·[a.val]?) b1
  simp only [List.getElem?_map, List.getElem?_ofFn] at this
  rw [dif_pos a.2] at this
  obtain ⟨g, hg, e⟩ := Option.map_eq_some_iff.1 this
  exact (congrArg _ (by rw [List.getD_eq_getElem?_getD]; exact congrArg (·.getD []) hg)).trans e

variable {b x v z}
/-- The circuit of these parts. -/
abbrev cirOf (x : Row) (v : List ℕ) (z : More.Pinned) : All.Circuit :=
  ⟨(rekey x v).c, 0, 1, 36 + 4 * (z.MU + z.M + 6), ⟨z.MU, z.M, 4⟩⟩

theorem good_at {L st w lay c s} (e : lay = layOf (narrow z (mats L) st)) (tie : Tie.check Tie.valQ L lay c s = true)
    (h1 : st.head? = some 1) (hW : (narrow z (mats L) st).Witness w) :
    Fidelity.Good limbs (fun a => w (z.ly.phys (addrOf lay c a))) s ∧
      ∀ i < 2 ^ z.ly.sl, w (z.ly.phys (addrOf lay c (stmt i))) = st.getD i 0 := by
  subst e
  obtain ⟨placed, within, -⟩ := Tie.check_sound Q Tie.valQ emb (narrow z (mats L) st) L _ _ emb_add emb_mul
    (fun _ => emb_of4 _ _ _ _) rfl rfl tie
  have a := meets_limbs _ _ _ w _ rfl h1 placed within hW
  have b := (pull_back _ _ _ _ _ _ w placed hW).stmt
  exact ⟨a, b⟩

attribute [local irreducible] Rec.whole in
theorem good_of (h : Parts b x v ⟨z.MU, z.M, 4⟩ z) {L} (hL : Tie.read (file b) = some L) {st w}
    (tie : Rec.tie b (file b) (P b) (Rec.recording ops Q.limb b) = true) (h1 : st.head? = some 1)
    (hW : (narrow z (mats L) st).Witness w) :
    let σ : ℕ → K := fun a => w (z.ly.phys (addrOf (layOf (narrow z 0 [])) (P b) a))
    Fidelity.Good limbs σ (Rec.whole ops Q.limb (cirOf x v z) {}).2 ∧ ∀ i < 2 ^ 12, σ (stmt i) = st.getD i 0 := by
  rw [← recording_eq ops Q.limb h.circuit, ← h.stack.2.2.2.2]
  generalize Rec.recording ops Q.limb b = s at tie ⊢
  rw [Rec.tie, h.lay 0 [], hL] at tie
  exact good_at rfl tie h1 hW

/-- The recording over any field, with that field's own sum and product. -/
def wholeF {R β : Type} [Field R] [Algebra K R] (X : Model K R) (D : Dims) (S : Stack) (cz : ℕ)
    (verify : List (Fidelity.Lc R) → List (Fidelity.Lc R) → List (Fidelity.Lc R) → M R (Left R β)) (clear : Left R β → List (Fidelity.Lc R)) :=
  Rec.root X.O D verify clear (Fold.fold X.O S cz)
theorem whole_eq (c : All.Circuit) : Rec.whole ops Q.limb c =
    wholeF limbs c.dims c.S c.cz (All.verifyRing ops Q.limb c 0) (·.rest.1.clear) := by
  unfold Rec.whole wholeF
  rfl

attribute [local irreducible] Rec.root Rec.whole in
theorem whole_sound {L σ} (f : (sysOf F₀ b x v ⟨z.MU, z.M, 4⟩ z L).Forced) {r}
    (hr : r = Rec.whole ops Q.limb (cirOf x v z) {}) (g : Fidelity.Good limbs σ r.2) :
    let y := sysOf F₀ b x v ⟨z.MU, z.M, 4⟩ z L
    let p := 36 + 4 * (z.MU + z.M + 6); let n := 2 ^ x.c.n / 64
    r.1.1.hashed.map (vk σ) = y.kind.pre.map Fields.word ++ (r.1.1.hashed.drop y.kind.pre.length).map (vk σ) ∧
    (∀ i < 7, σ (stmt (9 + i)) = hashK limbs (fun i => σ (stmt (16 + i))) 0x1d (r.1.1.hashed.map (vk σ)) i) ∧
    r.1.1.bits.map (vk σ) = said σ p n ∧
    (∀ i < 2064, vk σ (r.1.1.left.rest.1.clear.getD (Rec.place i) []) = σ (stmt (p + n + 27 + i))) ∧
    ∀ m, said σ (p + n) 27 = OneMessage.words m → ∃ Lf,
      OneMessage.Forces limbs y.kind.cls y.kind.clearAt y.kind.steps y.pinned.MU y.pinned.M y.pinned.Cz y.pinned.key
        (fun i => σ (stmt (16 + i))) m ((r.1.1.hashed.drop y.kind.pre.length).map (vk σ)) (r.1.1.bits.map (vk σ))
        { y.ran limbs σ [] r.1.1.left with left := Lf } ∧
      Fold.Folds limbs embAlg y.pinned.MU y.pinned.M y.pinned.Cz y.pinned.S (fun i => σ (stmt (16 + i)))
        (Fields.word 65535) (said σ 2 7) (Fold.P ⟨y.pinned, fun _ => Lf⟩)
        (Fold.v ⟨y.pinned, fun _ => Lf⟩) (Fold.acc limbs embAlg σ _) (view limbs σ r.1.2) := by
  intro y p n
  have one := g.one
  have e := hr
  rw [whole_eq, wholeF] at e
  have snd := (root_sound (X := limbs) (σ := σ) (D := (cirOf x v z).dims) (clear := (·.rest.1.clear)) (f limbs.U σ)
    (fun a b c => Fold.fold_all.1 K Q E4 limbs embAlg σ z.MU z.M (cirOf x v z).cz a b c word_zero') {} (by erw [← e]; exact g)).2
  erw [← e] at snd
  clear e hr g
  obtain ⟨s1, s2, s3, s4, s5, s6⟩ := snd
  refine ⟨s1, s2, s3, s5, fun m hm => ?_⟩
  obtain ⟨Lf, five, F⟩ := s4 m (by
    rw [← hm, lanesOf, said, List.map_map]
    exact List.map_congr_left fun i _ => (vk_var (X := limbs) _).trans
      (congrArg (fun a => σ (stmt (p + a + i))) (Nat.one_mul _)))
  have hf := s6.2.2.2.2 _ fun k hk => (@mem_filter _ _ (fun a => (zOf z.MU z.M (cirOf x v z).cz a).decidableEqNone) _ _).2
    ⟨mem_univ _, hk⟩
  have ky : ((List.range 7).map fun i => Fidelity.var limbs.O (stmt (2 + i))).map (vk σ) = said σ 2 7 := by
    rw [said, List.map_map]
    exact List.map_congr_left fun i _ => vk_var (X := limbs) _
  rw [vk_eq (ev_const one _), ky] at hf
  exact ⟨Lf, F, folds_of (y := y.pinned) rfl five hf⟩

attribute [local irreducible] Rec.whole in
theorem short_of (h : Parts b x v ⟨z.MU, z.M, 4⟩ z) (small : Rec.small b = true) {L σ r}
    (hr : r = (Rec.whole ops Q.limb (cirOf x v z) {}).1) :
    let t := (sysOf F₀ b x v ⟨z.MU, z.M, 4⟩ z L).ran limbs σ [] r.1.left
    r.1.hashed.length < 2 ^ 24 ∧ ShortLog t.last ∧ ShortLog (view limbs σ r.2) ∧
      t.opened.length ≤ 512 ∧ ∀ q ∈ t.opened, ShortPath q.row q.kids := by
  unfold Rec.small at small
  rw [h.circuit] at small
  dsimp only at small
  rw [← hr] at small
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at small
  obtain ⟨⟨⟨⟨q1, q2⟩, q3⟩, q4⟩, q5⟩ := small
  intro t
  have eo : t.opened = (r.1.left.rest.1.opened ++ r.1.left.rest.1.rest.opened).map (Paths.Opn.read σ) := by
    rw [List.map_append]; rfl
  refine ⟨(Built.shortPath_iff q2).1, Built.shortLog_view q3, Built.shortLog_view q1,
    by rw [eo, List.length_map]; exact q4, fun q hq => ?_⟩
  obtain ⟨q', hq', rfl⟩ := List.mem_map.1 (eo ▸ hq)
  exact (Built.shortPath_iff (q5 q' hq')).map _

theorem native_eq {b : Compile.Cls} {w y c n z ly r} (h1 : below F₀ file b.val = some y) (h2 : Rec.circuitOf b.val = some c)
    (h3 : systems.lookup b.val = some (n, z)) (h4 : Rec.lays.lookup b.val = some ly)
    (h5 : r = (Rec.whole ops Q.limb c {}).1) :
    native F₀ file P b w = some ⟨y, r.1, r.2, fun a => w (z.ly.phys (addrOf ly (P b.val) a))⟩ := by
  simp only [native, h1, h2, h3, h4, Option.bind_some, Option.map_some, h5]

attribute [local irreducible] Rec.whole in
theorem native_spec (hP : Premises F₀ file P) {T} {o : Sub} {w} (ht : o.list.length ≤ 1024)
    (hr : Relation (fixed F₀ file) (o.claim (fixed F₀ file) T) w) : ∃ n L x v, native F₀ file P o.seen.cls w = some n ∧
      o.seen.cls.val ∈ bytes ∧ below F₀ file o.seen.cls.val = some n.y ∧ n.y.pinned.ln = places o.list.length ∧
      (tree (keys o.list) (pairs T o.list) o.salt).x = x ∧ n.y.kind = kind (rekey x v) ∧ o.msg.length ≤ 207 ∧
      Gives n (Built.saltOf o.salt) o (hashed limbs (Built.saltOf o.salt) 0 0x1d (descriptor (keys o.list) (pairs T o.list) o.salt)) L := by
  obtain ⟨hcom, y, hy, ⟨-, f2, f3, -, f5, f6, f7⟩, hW, hacc⟩ := hr
  obtain ⟨b1, b2, b3⟩ := build_reads (fixed F₀ file) T o.list o.salt
  generalize hcl : o.claim (fixed F₀ file) T = cl at *
  replace hcom : cl.shown = build (fixed F₀ file) T o.list o.salt := by rw [hcom, ← hcl]; rfl
  obtain ⟨c1, c2, c3, c4⟩ : o.seen.cls = cl.cls ∧ o.msg = cl.msg ∧ o.seen.signers = cl.signers ∧ o.seen.value = cl.value :=
    hcl ▸ ⟨rfl, rfl, rfl, rfl⟩
  rw [← hcom] at b1 b2 b3
  have posns := b3 ht
  have hb := mem_bytes hy
  obtain ⟨x, v, S, z, h⟩ := parts hb
  obtain rfl : y = (x.c.n, z) := Option.some.inj (hy.symm.trans h.outer)
  obtain ⟨c, hc, hs⟩ := hP.1.1 _ hb
  obtain ⟨L, hL, stack, forced⟩ := h.tables (F₀ := F₀) hc hs
  obtain ⟨rfl, z4, z1, z2, -⟩ := id h.stack
  dsimp only at f3 hW hacc
  have ms : (fixed F₀ file).Ms cl.cls = mats L := by simp only [fixed, hL, Option.elim_some]
  obtain ⟨good, m⟩ := good_of h hL (hP.2 _ hb).1 (st := inK (cl.statement (fixed F₀ file) z)) (w := w)
    (by simp [inK, Claim.statement, word_one]) (witness_narrow (ms ▸ hW))
  obtain ⟨r, hr⟩ : ∃ r, r = Rec.whole ops Q.limb (cirOf x v z) {} := ⟨_, rfl⟩
  rw [← hr] at good
  have nat := native_eq (P := P) (w := w) (h.below (F₀ := F₀) hL) h.circuit h.outer (h.lay 0 []) (congrArg Prod.fst hr)
  generalize (fun a => w (z.ly.phys (addrOf (layOf (narrow z 0 [])) (P cl.cls.val) a))) = σ at good m nat
  obtain ⟨r1, r2, r3, r4, r5, r6, r7⟩ := reads _ cl z (by omega) f7 m
  rw [← f3] at r5 r6 r7
  have sh := short_of (F₀ := F₀) (L := L) (σ := σ) h (hP.2 _ hb).2 (congrArg Prod.fst hr)
  obtain ⟨s1, s2, s3, s5, s4⟩ := whole_sound forced hr good
  obtain ⟨Lf, F, hf⟩ := s4 _ r6
  rw [c1, c2]
  refine ⟨_, Lf, x, v, nat, hb, h.below hL, posns ▸ f3, h.tree (by rw [keys, List.length_map, ← posns]; exact f3), rfl, f6,
    Shown.said_wide (r3.trans b2), s1, fun i hi => ?_, c2 ▸ F, ?_, c4.trans (value_of r7 s5), ?_,
    acc_of hL ms stack z4 r4 hacc, rfl, sh⟩
  · rw [← s2 i hi, said_at r2 hi, List.getD_eq_getElem ((List.range 7).map _) _ (by simpa using hi), List.getElem_map,
      List.getElem_range, b1 ⟨i, hi⟩]
    exact (Shown.word_num _).symm.trans (congrArg Fields.word (Nat.mod_eq_of_lt (Shown.num_lt _)).symm)
  · have n6 : 6 ≤ x.pins.n := by have := h.size; omega
    rw [c3, s3, r5, ← h.size.2.1]
    refine Shown.End.indices_bitWords (kind (rekey x v)).cls _ n6 fun p hp => ?_
    have := mem_range.1 (f5 hp)
    show p < 2 ^ x.pins.n
    rw [h.size.2.1, f3, places]
    split_ifs <;> omega
  · have e : said σ 2 7 = List.ofFn (names F₀ cl.cls.val) := by
      rw [r1, inK, List.map_ofFn]
      exact congrArg List.ofFn (funext fun i => by simp only [names, Fin.ofNat_val_eq_self, Function.comp, fixed])
    rw [e] at hf
    exact hf

end Aggregate.High
