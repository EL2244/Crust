import Aggregate.Circuit.Proof.Fidelity.InnerWords
import Aggregate.Unregistered.Proof.Fidelity.BuiltPlay
import Aggregate.Unregistered.Proof.Fidelity.Pinned
import Aggregate.Unregistered.Proof.Fidelity.Shown
import Aggregate.Unregistered.Proof.Headline
import Aggregate.Unregistered.Proof.Parts
import Aggregate.Unregistered.Statement.Circuit
open Aggregate.Iop.ClaimFold Aggregate.Iop.Fidelity Aggregate.Iop.Fidelity.Shown.Any Aggregate.Iop.Fields Aggregate.Iop.Mod.Compiled

/-! # The aggregate for unregistered keys: the layer below the outer proof -/

noncomputable section
namespace Aggregate.Unregistered
open Classical Finset Aggregate.Iop Aggregate.Iop.Oracle Aggregate.Form Aggregate.Reader
open Aggregate.Iop.Compile (Cls)
open Aggregate.Iop.KeyLists (wd bitsOfK)
open Aggregate.Iop.Mod.Compiled (kindOf pinOf)
open Aggregate.Iop.Fields (K E4 word)
open Aggregate.Iop.Fidelity (limbs embAlg stmt said)
open Aggregate.Iop.Fidelity.Shown.Any Aggregate.Iop.Fidelity.Built.Any
open Aggregate.Iop.Fidelity.Pinned.Any (doms system bytes Passed address clearAddr Rest pinned_ok hosts has_of)
open Aggregate.Iop.FoldGame.Any (foldGame Miss caps)
open Common (Bytes)
open Fips204 (real Bound)

attribute [local irreducible] System.whole

variable {ts : List ℕ} {key : Cls → Seven} {file : ℕ → List UInt8} {P : ℕ → Tie.Cert}

theorem word_wd (k : K) : Fields.word (KeyLists.wd (Ran.num k)).val = k := by
  rw [KeyLists.wd, Fin.val_ofNat, Nat.mod_eq_of_lt (Shown.num_lt k), Shown.word_num]

theorem byte_facts : ∀ b : Cls, systems.lookup b.val ≠ none → b.val ∈ bytes ∧
    ∀ z ∈ All.Any.circuitOf b.val, z.k = proofs b ∧ z.c.n = slots b := by decide +kernel

theorem el_said (σ : ℕ → K) (a : ℕ) (v : Fin 4 → Word) (h : ∀ l : Fin 4, σ (Fidelity.stmt (a + l)) = Fields.word (v l).val) :
    Fold.el limbs embAlg (said σ a 4) = e4 v := by
  have := Shown.End.el_words limbs.U fun l => (v (.ofNat _ l)).val
  rw [e4_apply]
  refine Eq.trans (congrArg _ (List.map_congr_left fun l hl => ?_)) this
  have hl := List.mem_range.1 hl
  exact (h ⟨l, hl⟩).trans (by congr 3; exact Fin.ext (Nat.mod_eq_of_lt hl).symm)

theorem said_eq (σ : ℕ → K) (a : ℕ) (v : Fin 7 → K) (h : ∀ l : Fin 7, σ (Fidelity.stmt (a + l)) = v l) :
    said σ a 7 = List.ofFn v := List.ext_getElem (by simp [said]) fun i h1 _ => by
  simp only [said, List.getElem_map, List.getElem_range, List.getElem_ofFn]
  exact h ⟨i, by simpa [said] using h1⟩

theorem records_fit {F} {o : Sub} (h : o.Passes F) (c) : ∀ e ∈ (o.list c).map record, e.1.length = 1952 ∧ e.2.length = 64 := by
  intro e he
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 he
  exact ⟨h.2.2.1 x (mem_list hx), Fips204.h_length _ _⟩

theorem agrees_table {T n more} : ∀ c ∈ tableCells limbs ts (upperAt T) (lowerAt T) n,
    Agrees limbs (asked limbs (calls ts T n more)) c := fun c hc => by
  refine agrees_asked ?_
  have := tableCells_length limbs ts (upperAt T) (lowerAt T) n
  rw [calls, List.take_append, List.take_of_length_le (this.trans (by norm_num))]
  exact List.mem_append_left _ hc

theorem meets {β} {ys : List (Shown.Any.System β)} {y : Shown.Any.System β} (T) {o : Sub} {c σ} (ho : o.Passes (fixed ts key file P))
    (hc : c < proofs o.cls) (n1 : y.pinned.name = names key o.cls.val) (hv : y.pinned.MU + y.pinned.M + 6 = vars o.cls)
    (n5 : y.pinned.ln = slots o.cls) (good : Fidelity.Good limbs σ (y.whole ts).2)
    (σ' : ∀ i < 36 + 4 * vars o.cls + 23 * proofs o.cls,
      σ (Fidelity.stmt i) = Fields.word ((o.claim (fixed ts key file P) T).stmt.getD i 0).val) :
    Shown.Any.Meets ys (Built.Any.play ts y (upperAt T) (lowerAt T) ((o.list c).map record) (saltIn (salted (o.salt c)))
      (saltIn (salted o.id)) σ c) := by
  obtain ⟨-, w1, -, w3⟩ := words (F := fixed ts key file P) (o := o) T
  have fit := list_fits ho hc
  have rc := records_fit ho c
  have part (i) (hi : i < 23) : σ (Fidelity.stmt (36 + 4 * vars o.cls + 23 * c + i)) =
      Fields.word ((o.shows (fixed ts key file P) c).getD i 0).val := by rw [σ' _ (by omega), w3 c hc i hi]
  obtain ⟨f0, f1, f2⟩ := five (KeyLists.wd (16 + ((o.list c).map record).length))
    ((fixed ts key file P).dig (salted (o.salt c)) ((o.list c).map record)) (o.salt c) (o.point c)
    (e4.symm (recordsAt (slots o.cls) ((o.list c).map record) (e4 (o.point c))))
  refine ⟨good, said_eq _ _ _ fun l => ?_, said_eq _ _ _ fun l => ?_, said_eq _ _ _ fun l => ?_, ?_⟩
  · refine (σ' _ (by omega)).trans ?_
    rw [(w1 l).1]
    show _ = y.pinned.name l
    rw [n1, names, Fin.ofNat_val_eq_self]; rfl
  · refine (σ' _ (by omega)).trans ?_
    rw [(w1 l).2.1]
    show Fields.word (KeyLists.wd _).val = top limbs ts _ _ y.pinned.ln l
    rw [word_wd, n5]
  · refine (σ' _ (by omega)).trans ?_
    rw [(w1 l).2.2]; rfl
  · show let a := 36 + 4 * (y.pinned.MU + y.pinned.M + 6) + 23 * c
      let z := Fold.el limbs embAlg (said σ (a + 15) 4)
      σ (Fidelity.stmt a) = Fields.word (16 + (entriesOf limbs _ _).length) ∧ said σ (a + 1) 7 = List.ofFn (md limbs _ _) ∧
        said σ (a + 8) 7 = List.ofFn (saltIn _) ∧ Fold.el limbs embAlg (said σ (a + 19) 4) =
          Circuit.Unregistered.pt _ y.pinned.ln (FoldGame.Any.rowsOf ((foldReader ys).pairs (entriesOf limbs _ _)))
            (fun i => z ^ 2 ^ (13 + i)) fun i => z ^ 2 ^ i
    rw [hv, pairs_entries rc, entries_length fun e he => (rc e he).2, n5]
    intro a z
    have z' : z = e4 (o.point c) := el_said σ _ _ fun l => by
      rw [Nat.add_assoc _ 15]; exact (part _ (by omega)).trans (congrArg (fun v : Word => Fields.word v.val) (f2 l).1)
    refine ⟨(part 0 (by omega)).trans ((congrArg (fun v : Word => Fields.word v.val) f0).trans ?_), said_eq _ _ _ fun l => ?_,
      said_eq _ _ _ fun l => ?_, ?_⟩
    · rw [KeyLists.wd, Fin.val_ofNat, Nat.mod_eq_of_lt (by rw [List.length_map]; omega)]
    · rw [Nat.add_assoc _ 1]
      exact (part _ (by omega)).trans ((congrArg (fun v : Word => Fields.word v.val) (f1 l).1).trans (word_wd _))
    · rw [Nat.add_assoc _ 8]; exact (part _ (by omega)).trans (congrArg (fun v : Word => Fields.word v.val) (f1 l).2)
    · rw [z']
      refine (el_said σ _ _ fun l => ?_).trans (e4.apply_symm_apply _)
      rw [Nat.add_assoc _ 19]; exact (part _ (by omega)).trans (congrArg (fun v : Word => Fields.word v.val) (f2 l).2)

/-- The native runs where the outer relation holds. -/
theorem native_spec (H : Premises ts key file P) (T) {o : Sub} {w c kd} (ho : o.Passes (fixed ts key file P))
    (hkd : kd ∈ Mod.Compiled.kindOf More.pinned o.cls)
    (hw : ((o.claim (fixed ts key file P) T).sys (Pinned.Any.matrices file) kd).Witness w)
    (hc : c < proofs o.cls) : ∃ y ∈ system (names key) file o.cls.val, ∀ p, p = Built.Any.play ts y (upperAt T)
      (lowerAt T) ((o.list c).map record) (saltIn (salted (o.salt c))) (saltIn (salted o.id))
        (fun v => w (address P o.cls v)) c → ∀ D, D = asked limbs (calls ts T (slots o.cls) (playCells p)) →
      y.pinned.ln = slots o.cls ∧ Ruled (built key file) doms D p ∧ Shown.Any.Meets (built key file) p ∧ Recorded doms D p ∧
      ClaimFold.Holds (entrySum y.pinned.MU y.pinned.M y.pinned.key)
        (Fold.acc limbs embAlg (fun v => w (address P o.cls v)) (y.pinned.MU + y.pinned.M + 6)) ∧
      ∃ l ∈ (y.whole ts).1.1[c]?, ∀ i < 2928,
        (y.ran limbs (fun v => w (address P o.cls v)) l.left).clear.getD i 0 = w (clearAddr ts P o.cls c i) := by
  obtain ⟨hts, hP, hsm, inj⟩ := H
  have ok := (pinned_ok ts _ file P hP inj).1
  obtain ⟨hb, hz⟩ := byte_facts o.cls ho.2.2.2.1
  obtain ⟨y, hy, z, hz', ⟨n1, n2, n3, n4, n5, -, room⟩, host⟩ := hosts ts (names key) file P o.cls hP hb
  obtain ⟨k1, k2⟩ := hz z hz'
  rw [k1] at n4; rw [k2] at n5
  have hv : y.pinned.MU + y.pinned.M + 6 = vars o.cls := by rw [n2, n3, vars]
  obtain ⟨sum, wit⟩ := host (o.claim (fixed ts key file P) T) kd rfl
  obtain ⟨w0, -, w2, -⟩ := words (F := fixed ts key file P) (o := o) T
  obtain ⟨good, said', clear⟩ := wit w w0 hw
  rw [hv, n4] at room
  have σ' := fun i (hi : i < _) => said' i (hi.trans_le room)
  have fit := list_fits ho hc
  refine ⟨y, hy, ?_⟩
  rintro p hp D hD
  have rc := records_fit ho c
  obtain ⟨few, pl⟩ := played (D := D) (a := upperAt T) (b := lowerAt T) (L := (o.list c).map record)
    (s := saltIn (salted (o.salt c))) (f := saltIn (salted o.id)) (σ := fun v => w (address P o.cls v)) (c := c) hP ok hb hy
    (List.mem_filterMap.2 ⟨_, hb, hy⟩) (hsm _ hb) hts (n4 ▸ hc)
    (List.ne_nil_of_length_pos (by rw [List.length_map]; exact fit.1)) (fun e he => (rc e he).2)
    (by rw [List.length_map, n5]; exact fit.2.1)
  rw [← hp, n5] at few pl
  obtain ⟨hR, hC⟩ := pl fun x hx => hD ▸ agrees_asked (by rwa [calls, List.take_of_length_le (few.trans (by norm_num))])
  obtain ⟨l, hl⟩ : ∃ l, (y.whole ts).1.1[c]? = some l :=
    ⟨_, List.getElem?_eq_getElem (whole_length y ts ▸ n4 ▸ hc)⟩
  refine ⟨n5, hR, hp ▸ meets T ho hc n1 hv n5 good σ', hC, ?_, l, hl, clear c l hl⟩
  have el (i) (hi : i ≤ vars o.cls) := el_said (fun v => w (address P o.cls v)) (32 + 4 * i)
    (fun l => o.acc.getD (4 * i + l) 0) fun l => (σ' _ (by omega)).trans (by rw [Nat.add_assoc, w2 _ (by omega)])
  have a := ho.2.2.2.2.2 kd hkd
  have s := sum fun k => e4 fun l => o.acc.getD (4 * (vars o.cls - 1 - k) + l) 0
  show entrySum _ _ _ (Fold.acc _ _ _ _).1 = (Fold.acc _ _ _ _).2
  have m : (More.Claim.sys (Pinned.Any.matrices file) (o.claim (fixed ts key file P) T) kd).tab =
      (More.Claim.sys (fixed ts key file P).Ms ⟨o.id, o.cls, []⟩ kd).tab := rfl
  rw [m] at s
  refine Eq.trans (congrArg _ (funext fun k => ?_)) (s.symm.trans (Eq.trans a ?_))
  · have := el (vars o.cls - 1 - k.val) (by omega)
    rw [← this, ← hv]; rfl
  · refine (el _ le_rfl).symm.trans ?_
    rw [← hv]; rfl

theorem asked_some {A : List Input} {x u} (d : asked limbs A x = some u) : x ∈ A ∧ u = Built.Any.value limbs x := by
  unfold asked at d
  split_ifs at d with a
  exact ⟨a, (Option.some.inj d).symm⟩

theorem clash_iff (A : List Input) : (inners key file).system.ST (asked limbs A) ↔
    (firstClash key file A).1 ≠ (firstClash key file A).2 ∧
      hash key file (firstClash key file A).1 = hash key file (firstClash key file A).2 := by
  unfold firstClash
  cases hf : List.find? _ (A ×ˢ A) with
  | none =>
    refine ⟨?_, fun a => (a.1 rfl).elim⟩
    rintro ⟨x, x', u, u', ne, d1, d2, lab, key'⟩
    obtain ⟨a1, rfl⟩ := asked_some d1
    obtain ⟨a2, rfl⟩ := asked_some d2
    exact absurd (decide_eq_true ⟨ne, Prod.ext lab key'⟩)
      (List.find?_eq_none.1 hf (x, x') (List.mem_product.2 ⟨a1, a2⟩))
  | some z =>
    have h1 := List.find?_some hf
    have h2 := List.mem_product.1 (List.mem_of_find?_eq_some hf)
    have h1 := of_decide_eq_true h1
    exact ⟨fun _ => h1, fun _ => ⟨z.1, z.2, _, _, h1.1, if_pos h2.1, if_pos h2.2, (Prod.ext_iff.1 h1.2).1,
      (Prod.ext_iff.1 h1.2).2⟩⟩

theorem play_fields {β} (y : Shown.Any.System β) (a b a' b' L s f σ c) : let p := Built.Any.play ts y a b L s f σ c
    let q := Built.Any.play ts y a' b' L s f σ c
    (p.y = y ∧ p.u = limbs.U ∧ p.σ = σ ∧ p.c = c ∧ p.ts = ts ∧ p.list p.c = entriesOf limbs s L ∧ p.salt p.c = s ∧
      p.com = (tree ts a b y.pinned.ln).descriptor limbs ∧ p.word = (tree ts a b y.pinned.ln).word limbs) ∧
    q.inner = p.inner ∧ q.fold = p.fold ∧ q.σ = σ ∧ playCells q = playCells p :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, by rw [Built.Any.play, Built.Any.play], by rw [Built.Any.play, Built.Any.play], rfl,
    by simp only [playCells, Built.Any.play]⟩

theorem clear_eq (c : Ran.Any.Class) (s) (cl : List K) (g : ℕ → K) (h : ∀ i < 2928, cl.getD i 0 = g i) :
    ∀ k < 16, ((fun k x => (Top.clearAt k x).elim 0 fun i => bitsOfK (g i)) : ℕ → ℕ → BitVec 64) k =
      (c.head Top.clearAt s cl).clear k := fun k hk => funext fun x => by
  show (Top.clearAt k x).elim 0 _ = (Top.clearAt k x).elim 0 _
  rcases e : Top.clearAt k x with _ | a
  · simp only [Option.elim_none]
  · have : a < 2928 := by
      unfold Top.clearAt at e
      split_ifs at e with c1 c2 <;> obtain rfl := Option.some.inj e
      · have := mem_Icc.1 c1; omega
      · have := mem_Icc.1 c2.1; omega
    simp only [Option.elim_some, h a this, Shown.End.bits_num]

theorem three_cases (H : Premises ts key file P) (T) {o : Sub} {w e kd} (ho : o.Passes (fixed ts key file P))
    (hkd : kd ∈ Mod.Compiled.kindOf More.pinned o.cls)
    (hw : ((o.claim (fixed ts key file P) T).sys (Pinned.Any.matrices file) kd).Witness w)
    (hc : o.leaf e < proofs o.cls) :
    Runs ts key file T (innerProof ts key file P o w e) (Ring.read fun k x =>
      (Top.clearAt k x).elim 0 fun i => bitsOfK (w (clearAddr ts P o.cls (o.leaf e) i))) ∨
    (inners key file).system.ST (asked limbs (challenge ts key file P T o w e)) ∨
    let x := foldRun ts key file P T o w e
    Folds key file x.1 x.2.1 x.2.2 ∧ ClaimFold.Holds x.2.2.2.1 x.2.2.2.2 ∧ ∃ c ∈ x.1, ¬ ClaimFold.Holds c.2.1 c.2.2 := by
  have ok := (pinned_ok ts _ file P H.2.1 H.2.2.2).1
  obtain ⟨y, hy, h⟩ := native_spec H T ho hkd hw hc
  have hy := Option.mem_def.1 hy
  obtain ⟨y₀, x, pin, L₀, has⟩ := has_of (names key) H.2.1 (byte_facts o.cls ho.2.2.2.1).1
  have kind : y.kind.clearAt = Top.clearAt := by rw [Option.some.inj (hy.symm.trans has.system)]; rfl
  obtain ⟨⟨e1, e2, e3, e4', e5, e6, e7, e8, e9⟩, q1, q2, q3, q4⟩ := play_fields (ts := ts) y (upperAt T) (lowerAt T) 0 0
    ((o.list (o.leaf e)).map record) (saltIn (salted (o.salt (o.leaf e)))) (saltIn (salted o.id))
    (fun v => w (address P o.cls v)) (o.leaf e)
  have h := h _ rfl _ rfl
  have hr := congrArg (Option.map fun y => Built.Any.play ts y 0 0 ((o.list (o.leaf e)).map record)
    (saltIn (salted (o.salt (o.leaf e)))) (saltIn (salted o.id)) (fun v => w (address P o.cls v)) (o.leaf e)) hy
  rw [Option.map_some, ← native] at hr
  generalize Built.Any.play ts y (upperAt T) (lowerAt T) _ _ _ _ _ = p at *
  generalize Built.Any.play ts y 0 0 _ _ _ _ _ = r at *
  obtain ⟨hln, hR, hM, hC, hacc, l, hl, clear⟩ := h
  have q : innerProof ts key file P o w e =
      ⟨slots o.cls, o.list (o.leaf e), o.salt (o.leaf e), p.inner, playCells p⟩ := by
    rw [innerProof, hr, Option.elim_some, Option.elim_some, q1, q4]
  have hall : challenge ts key file P T o w e = calls ts T (slots o.cls) (playCells p) := by rw [challenge, q]
  have three := three _ _ _ _ p ok hR hM hC
  rw [e6, e7, e8, e9, e1, e2, e3, e4', e5, hln, show Shown.unit limbs.U = limbs from rfl] at three
  rcases three with st | ⟨L, hF, i, hi⟩ | ⟨⟨opened, ha⟩, adm, salt, com, cuts, head⟩
  · exact .inr (.inl (hall ▸ st))
  · have hf : (foldReader (built key file)).fold p.fold.start = some ⟨y.pinned, L⟩ :=
      FoldGame.Any.fold_of_admits (fold_ok_game ok).keys hF.2.1
    refine .inr (.inr ?_)
    rw [foldRun, hr, Option.bind_some, q2, q3, hf, Option.map_some, Option.getD_some, hall]
    exact ⟨⟨_, _, hF, rfl, rfl⟩, hacc, _, (List.mem_ofFn' _ _).2 ⟨i, rfl⟩, hi⟩
  · refine .inl ?_
    rw [q]
    refine ⟨_, (byte_facts o.cls ho.2.2.2.1).1, y, hy, hln, adm, cuts, salt, com, ?_, opened, ha⟩
    rw [head l hl, kind]
    exact Ring.read_congr (clear_eq _ _ _ _ clear)

theorem no_system : Mod.Compiled.kindOf More.pinned 0 = none := by decide +kernel

theorem witness_of {F : Fixed} {b S T s₀} {o : Sub} {w} (h : (form F b S).proof.rel ((form F b S).stmt T s₀ o) w) :
    o.Salted (S.fits s₀) ∧ ∃ kd ∈ Mod.Compiled.kindOf More.pinned o.cls, ((o.claim F T).sys F.Ms kd).Witness w := by
  have hfit : o.Salted (S.fits s₀) := by_contra fun a => by
    simp only [form, if_neg a] at h
    obtain ⟨kd, hk, -⟩ := h
    exact absurd (no_system.symm.trans hk) (by simp)
  simp only [form, if_pos hfit] at h
  exact ⟨hfit, h⟩

theorem Proof.fidelity : Fidelity := by
  intro ts key file P b S H h ⟨o, w, e⟩ ⟨⟨hT, hs, ho⟩, hrel, hmem⟩
  change Sub at o
  change Bytes × Bytes at e
  dsimp only at hT hs ho hrel hmem
  obtain ⟨hfit, kd, hkd, hw⟩ := witness_of hrel
  obtain ⟨hc, he⟩ := leaf_spec ho hmem
  have fit := list_fits ho hc
  have idx := List.idxOf_lt_length_of_mem he
  have val : (o.position e).val = (o.list (o.leaf e)).idxOf e :=
    Nat.mod_eq_of_lt (idx.trans_le fit.2.2)
  refine ⟨mem_filter.2 ⟨mem_univ _, val.trans_lt idx⟩, (card_le_univ _).trans_eq (Fintype.card_fin _), ?_, ?_⟩
  · show (o.list (o.leaf e)).getD (o.position e).val _ = e
    rw [val, List.getD_eq_getElem _ _ idx, List.getElem_idxOf]
  · rcases three_cases H h.table ho hkd hw hc with a | a | a
    · exact .inl ⟨hs.1 _ hc, hfit.1 _ hc, ⟨hT, fit.2.2, fun x hx => ho.2.2.1 x (mem_list hx), rfl, fun _ => rfl⟩, a⟩
    · refine .inr (.inl ?_)
      simp only [Layers.Collides, layers]
      exact (clash_iff _).1 a
    · refine .inr (.inr ?_)
      simp only [Layers.Misfolds, layers]
      exact a

theorem Proof.below : Below := fun ts key file P b S Z h =>
  let s := splits _ _ _ _ _ Z (fidelity ts key file P b S h)
  ⟨s.1, (s.2.2 _ binds).trans ((add_le_add_left wide_zero _).trans (zero_add _).le)⟩

theorem Proof.joined : Joined := fun ts key file P b S U n A h hA =>
  (headline _ b S U n A hA).trans (add_le_add le_rfl (sum_le_sum fun _ _ => add_le_add le_rfl (below ts key file P b S _ h).1))

theorem Proof.joinedQuantum : JoinedQuantum := by
  intro ts key file P b S U W _ N F G i g A q d n a e ha he h hA M
  exact (@headlineQuantum F b S U W _ N i g A q d n a e ha he hA).trans
    (add_le_add le_rfl (sum_le_sum fun _ _ => add_le_add le_rfl (below ts key file P b S _ h).1))

theorem bad_of_runs (H : Premises ts key file P) {T} {π : InnerProof} {places signer d} (hn : Names T π places signer)
    (hr : Runs ts key file T π d) (b : Bound) (hno : ¬ ∃ X, digest.Opens T places d X ∧ ∀ β ∈ places,
      Valid (mldsa65 real b) (signer β).1 (signer β).2
        (signatureOf real (signer β).1 (signer β).2 (Digest.Family.spread (limit := 1008) (X β)))) :
    Bad key file (asked limbs (calls ts T π.slots π.calls)) := by
  have ok := (pinned_ok ts _ file P H.2.1 H.2.2.2).1
  obtain ⟨c, hc, y, hy, hln, adm, -, -, com, rfl, opened, ha⟩ := hr
  obtain ⟨hT, hl, hk, rfl, hsig⟩ := hn
  have hys : y ∈ built key file := List.mem_filterMap.2 ⟨c, hc, hy⟩
  obtain ⟨y₀, x, pin, L₀, has⟩ := has_of (names key) H.2.1 hc
  have ey := Option.some.inj ((Option.mem_def.1 hy).symm.trans has.system)
  have xn : x.c.n = π.slots := by rw [← hln, ey, has.cls.2.1]; rfl
  by_contra hbad
  have reg := reg_of (ts := ts) (a := upperAt T) (b := lowerAt T) ok hys has.cls.1 (by rw [ey]; rfl)
    (xn ▸ agrees_table (ts := ts) (T := T) (n := π.slots) (more := π.calls)) adm (xn ▸ com)
  obtain ⟨t, hG⟩ := good_of (kindOf_eq ok hys adm) ha hbad (xn ▸ reg.2)
  rw [pairs_entries fun e he => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 he
    exact ⟨hk x hx, Fips204.h_length _ _⟩] at hG
  obtain ⟨X, h1, h2⟩ := opens_of_good hT hl hk (fun i => by simp [upperAt, lowerAt]) hG b
  exact hno ⟨X, h1, fun i hi => hsig i ▸ h2 i (mem_filter.1 hi).2⟩

theorem bad_of_folds (H : Premises ts key file P) {cs π} {c : Evaluation} (h : Folds key file cs π c)
    (hold : ClaimFold.Holds c.2.1 c.2.2) (no : ∃ c ∈ cs, ¬ ClaimFold.Holds c.2.1 c.2.2) : Bad key file (asked limbs π.1) := by
  obtain ⟨f, acc, hF, rfl, rfl⟩ := h
  obtain ⟨c, hc, no⟩ := no
  obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ _).1 hc
  exact hF.miss (pinned_ok ts _ file P H.2.1 H.2.2.2).1 hold ⟨j, no⟩

theorem Proof.events : Events := by
  intro ts key file P b S H F L
  rintro p ⟨o, w, e⟩ x (⟨h, hno⟩ | h | h)
  · have names : Names p.1 (innerProof ts key file P o w e) x.places x.signer := h.2.2.1
    have runs : Runs ts key file p.1 (innerProof ts key file P o w e) x.digest := h.2.2.2
    have := bad_of_runs H names runs b hno
    have e : (innerProof ts key file P o w e).slots = slots (Sub.cls o) := rfl
    rw [e] at this
    unfold challenge
    exact this
  · refine .inl ((clash_iff _).2 ?_)
    simp only [L, Layers.Collides, layers] at h
    exact h
  · have := bad_of_folds H h.1 h.2.1 h.2.2
    obtain ⟨c, hc, -⟩ := h.2.2
    change c ∈ (foldRun ts key file P p.1 o w e).1 at hc
    change Bad key file (asked limbs (foldRun ts key file P p.1 o w e).2.1.1) at this
    unfold foldRun at hc this
    generalize native ts key file P 0 0 o w (Sub.leaf o e) = r at hc this
    rcases r with _ | r
    · cases hc
    · rw [Option.bind_some] at hc this
      generalize (foldReader (built key file)).fold r.fold.start = f at hc this
      rcases f with _ | f
      · cases hc
      · exact this

theorem Proof.idealHash : IdealHash := by
  intro key file hT inj Mem _ _ _ k A ψ q d n hA hψ
  have h := bound _ Mem _ doms k A ψ q d n (Pinned.Any.ok_of_tables _ file hT inj) hA hψ
  exact ⟨fun hq => (h.2 hq).trans (le_of_eq (by simp [caps]; norm_num)), h.1⟩

end Aggregate.Unregistered
