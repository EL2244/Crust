import Aggregate.Costed.Main
import Aggregate.Trees.Proof.Ideal
import Aggregate.Trees.Proof.Top
import Aggregate.Trees.Statement.Costed
import Cost.Proof.Int
open Aggregate.Iop.Fidelity Aggregate.Iop.KeyLists

/-! # The tree's descent at counted cost: proofs -/

noncomputable section
namespace Aggregate.Tree
open Classical Finset Aggregate.Iop Aggregate.Iop.Compile Aggregate.Reader Aggregate.Form Digest.Family Aggregate.Tree.Rec Aggregate.Descent Cost
open Cost.Data (code)
open Aggregate.Iop.KeyLists (Lst Addr Salt addr)
open Common (Bytes)

theorem readable {K : Digest.Family.Trapdoor treeRing} {M : ℕ → KeyMatrix treeRing} {valid s cs ci j} {φ : Spot → ZMod Digest.P}
    (hn : IsNarrow treeRing M s j K) (hci : ci ≤ 64) : Readable (trapdoor K M (some j) valid) ⟨s, cs, ci, φ⟩ := by
  obtain ⟨hj, E, hE, narrow⟩ := hn
  have least (i) (hi : i ∈ s) (v) : |noise K M (some j) i v| ≤ |E i 0 0 v| := by
    have e := congrFun (congrFun (hE i hi) 0) 0
    have : down 4096 Digest.P (noise K M (some j) i) = down 4096 Digest.P (E i 0 0) := by
      rw [down_noise, show M i (.inr 0) 0 = _ from e, Matrix.add_apply, Matrix.add_apply, Matrix.mul_apply,
        show ∀ f : Fin treeRing.rank → RP treeRing, ∑ t, f t = f 0 from fun f => Fin.sum_univ_one f]
      by_cases hij : i = j
      · subst hij
        rw [if_pos rfl, if_pos rfl, Matrix.smul_apply, Matrix.one_apply_eq]
        exact (fun a b c : RP treeRing => (by ring : a + b + c - a - c = b)) _ _ _
      · rw [if_neg hij, if_neg fun e => hij (Option.some.inj e).symm, Matrix.zero_apply]
        exact (fun a b c : RP treeRing => (by ring : a + b + c - a - c = b)) _ _ _
    rw [noise, Digest.Poly.of_apply]
    exact least_lift _ _ ((congrFun this v).symm.trans (congrFun (down_noise i) v))
  refine ⟨⟨j, hj, rfl⟩, fun u => ?_, fun X hX u => ?_⟩
  · have wide := narrow 0 0 u.1 ((bound_spot u.1).2 u.2)
    simp only [show ∀ f : Fin treeRing.rank → ℤ, ∑ t, f t = f 0 from fun f => Fin.sum_univ_one f] at wide
    have le : ∑ i ∈ s, ∑ v, |noise K M (some j) i (u.1 - v)| * (Digest.Family.half (treeRing.bound 0 0 v) : ℤ) ≤
        ∑ i ∈ s, ∑ v, |E i 0 0 (u.1 - v)| * (Digest.Family.half (treeRing.bound 0 0 v) : ℤ) := sum_le_sum fun i hi =>
      sum_le_sum fun v _ => mul_le_mul_of_nonneg_right (least i hi _) (Int.natCast_nonneg _)
    have k0 : 0 ≤ ∑ v, |K 0 0 v| := sum_nonneg fun _ _ => abs_nonneg _
    have c : (ci : ℤ) ≤ 64 := by exact_mod_cast hci
    have h1 : ((Digest.Family.half treeRing.ρ : ℕ) : ℤ) = 818880 := by norm_num [Digest.Family.half]
    have h2 : ((Digest.Family.half treeRing.ρ' : ℕ) : ℤ) = 2146709440 := by norm_num [Digest.Family.half]
    rw [h1, h2] at wide
    simp only [most, Tree.least, trapdoor, sum_add_distrib, sum_sub_distrib, Digest.Poly.of_apply]
    generalize ∑ v, |K 0 0 v| = κ at *
    have := mul_le_mul_of_nonneg_right c (show 0 ≤ κ * 12795 + 33542335 by omega)
    have e : (treeRing.Λ : ℤ) = Digest.Λ := rfl
    nlinarith
  · have x := hX.1 0 0 u.1
    rw [show digitsOf X 0 0 u.1 = X u from dif_pos u.2] at x
    have room : Digest.Λ * (treeRing.bound 0 0 u.1 + 1) ≤ Digest.P := (Digest.Main.members.2 6048).1 0 0 u.1
    refine ⟨x.1, ?_⟩
    have : (Digest.Λ : ℤ) * (treeRing.bound 0 0 u.1 + 1) ≤ Digest.P := by exact_mod_cast room
    show (X u + 1) * (Digest.Λ : ℤ) ≤ _
    nlinarith [x.2, Int.natCast_nonneg Digest.Λ]

/-- The tuple of a child. -/
def tupleOf {tables} : (parts tables).Obj → Written ℕ DigestSum
  | .inner u z => (parts tables).tuple u z | .middle x _ i => x.tuple i
theorem kid_within {tables} {n : (parts tables).Node} (h : n.Holds) {d}
    (hd : d ∈ ((parts tables).shape Spot Digest.P (tests tables)).kids n) : (tupleOf d).set ⊆ n.head.2.1 := by
  cases n with
  | wrap x u y =>
    obtain rfl := List.mem_singleton.1 hd
    intro i hi
    have hi : i ∈ (x.tuple false).set := by rw [h.2.1]; exact hi
    simp [Parts.Node.head, Parts.Middle.signers, hi]
  | join x y z c =>
    have up (r) : (x.tuple r).set ⊆ x.signers := by cases r <;> simp [Parts.Middle.signers]
    rcases List.mem_append.1 hd with hd | hd <;> obtain ⟨r, rfl⟩ := Descent.Proof.eq_of_both hd
    · exact fun i hi => up r (by rw [(h.2 r).1]; simp [show i ∈ (y.1.tuple r).set from hi])
    · exact fun i hi => up (r ^^ c) (by rw [(h.2 (r ^^ c)).1]; simp [show i ∈ (z.1.tuple r).set from hi])
  | outer pub set acc ys =>
    obtain ⟨y, hy, e⟩ := List.mem_flatMap.1 hd
    obtain ⟨r, rfl⟩ := Descent.Proof.eq_of_both e
    exact subset_trans (by cases r <;> simp [Parts.Middle.signers, tupleOf]) (h y hy).2.1
theorem kid_pub {tables} {n : (parts tables).Node} (h : n.Holds) {x π r}
    (hd : Parts.Obj.middle x π r ∈ ((parts tables).shape Spot Digest.P (tests tables)).kids n) : x.pub = n.head.1 := by
  cases n with
  | wrap _ _ _ => cases List.mem_singleton.1 hd
  | join p y z _ =>
    rcases (List.mem_append.1 hd).imp both_eq both_eq with ⟨rfl, -⟩ | ⟨rfl, -⟩
    exacts [(h.1 y.1 (by simp)).2.1, (h.1 z.1 (by simp)).2.1]
  | outer pub _ _ ys =>
    obtain ⟨y, hy, e⟩ := List.mem_flatMap.1 hd
    exact (both_eq e).1 ▸ (h y hy).1

variable {F : Fixed} {J : ℕ} {f : Files} {b : Fips204.Bound}
theorem bad_iff {r : (shape f).Run} {d} : (shape f).bad r d = true ↔
    ¬ Decodable r.trapdoor ⟨(tupleOf d).set, (tupleOf d).cs, (tupleOf d).ci, r.phase (tupleOf d).digest⟩ := by
  cases d <;> exact decide_eq_true_iff
theorem refuses_iff {r : (shape f).Run} {d} : refuses f r d ↔
    ¬ Costed.passes r.trapdoor ⟨(tupleOf d).set, (tupleOf d).cs, (tupleOf d).ci, r.phase (tupleOf d).digest⟩ := by
  cases d <;> rfl

/-- In a valid run the test refuses exactly the bad tuples within the list. -/
theorem refuses_bad {h : (scheme F J f b).Held} {o : Sub} (hv : (run F J f b h o).valid) {d}
    (hd : ↑(tupleOf d).set ⊆ Set.Iio o.list.length) : refuses f (run F J f b h o) d ↔ (shape f).bad (run F J f b h o) d = true := by
  refine refuses_iff.trans (Iff.trans ?_ bad_iff.symm)
  have test := Costed.tests (run F J f b h o).trapdoor
    ⟨(tupleOf d).set, (tupleOf d).cs, (tupleOf d).ci, (run F J f b h o).phase (tupleOf d).digest⟩ (by decide)
  refine not_congr ⟨test.1, fun dec => test.2 (fun ⟨j, hj, star⟩ => ?_) dec⟩
  obtain ⟨-, taken, -, hn⟩ := hv
  have star : ((keys o.list).map addr).idxOf? h.place = some j := star
  have jl : j < o.list.length := hd hj
  have place : addr (key o.list j) = h.place := by
    obtain ⟨_, e, -⟩ := List.idxOf?_eq_some_iff.1 star
    rwa [List.getElem_map, ← key_eq jl] at e
  have inj : Set.InjOn (fun i => addr (key o.list i)) (tupleOf d).set := (addr_inj taken).mono hd
  have back : (Streams.digest source Addr).shift h.place ((digest.shift h.place).symm h.table) = h.table :=
    Equiv.apply_symm_apply _ _
  have narrow := hn h.place ((tupleOf d).set.image fun i => addr (key o.list i)) (place ▸ mem_image_of_mem _ hj)
    (card_image_le.trans (dec.1 ▸ dec.2.1)) fun β hβ => by
      obtain ⟨i, hi, rfl⟩ := mem_image.1 hβ
      refine (Streams.Proof.read_shift source h.place _ _).symm.trans ?_
      rw [back]
      exact (taken.2.2 _ (by rw [key_eq (hd hi)]; exact List.getElem_mem _)).2.1
  rw [back, ← place] at narrow
  show Readable (trapdoor h.trapdoor (pairOf h.table o.list) (((keys o.list).map addr).idxOf? h.place) _) _
  rw [star]
  exact readable (narrow_comp (g := fun i => addr (key o.list i)) inj hj narrow) dec.2.2.1

theorem list_size {α : Type} [Data α] (l : List α) (m : ℕ) (h : ∀ a ∈ l, (code a).size ≤ m) :
    (code l).size ≤ l.length * (m + 1) + 1 := by
  induction l with
  | nil => simp [code, Val.size]
  | cons a l ih =>
    have := h a (by simp); have := ih fun a ha => h a (by simp [ha])
    show (code a).size + (code l).size + 1 ≤ _
    rw [List.length_cons, Nat.succ_mul]; omega

theorem bytes_size (y : Bytes) : (code y).size ≤ 8 * y.length + 2 := by
  show (Nat.ofDigits 256 (y.map Fin.val ++ [1])).size + 1 ≤ _
  refine Nat.succ_le_succ (Nat.size_le.2 ?_)
  have := Nat.ofDigits_lt_base_pow_length (b := 256) (l := y.map Fin.val) (by norm_num) fun x hx => by
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx; exact y.2
  rw [Nat.ofDigits_append, Nat.ofDigits_singleton, pow_succ, pow_mul, show 2 ^ 8 = 256 from rfl]
  rw [List.length_map] at this ⊢
  omega
theorem small_size {s : Said} (h : s.Small) : (code s).size ≤ 2 ^ 30 := by
  obtain ⟨⟨l, σ, m⟩, k, w, i⟩ := s
  obtain ⟨h1, h2, h3, h4⟩ := h
  have a := list_size l 15684 fun e he => by
    have := bytes_size e.1; have := Nat.size_le.2 (h2 e he).2; have := (h2 e he).1
    show (code e.1).size + (e.2.size + 1) + 1 ≤ _; omega
  have b := bytes_size (List.ofFn σ)
  have c := bytes_size m
  have d : (code k).size ≤ 12 := by
    rcases k with k | k
    · have := Nat.size_le.2 (show k.val < 2 ^ 8 from k.2); show 1 + (k.val.size + 1) + 1 ≤ _; omega
    · cases k <;> decide
  have e := list_size w 65 fun x _ => Nat.succ_le_succ (Nat.size_le.2 x.2)
  have g : (code i).size ≤ 4 := Nat.succ_le_succ (Nat.size_le.2 i.2)
  rw [List.length_ofFn] at b
  dsimp only at h1 h3 h4
  show ((code l).size + ((code (List.ofFn σ)).size + (code m).size + 1) + 1) +
    ((code k).size + ((code w).size + (code i).size + 1) + 1) + 1 ≤ _
  omega
theorem small_of {lose : Play f} (hl : ¬ (shape f).rel lose.2.1) {s : Said} (h : (shape f).rel (s.move f lose).2.1) : s.Small :=
  by_contra fun n => hl (by rwa [Said.move, if_neg n] at h)
theorem vec_inj {n : ℕ} {f g : Fin n → ℤ} (h : code f = code g) : f = g := List.ofFn_injective (Inj.out (α := List ℤ) h)
theorem vec_size {n : ℕ} (f : Fin n → ℤ) (h : ∀ u, |f u| ≤ 1) : (code f).size ≤ n * 6 + 1 := by
  have := list_size (List.ofFn f) 5 fun x hx => by
    obtain ⟨u, rfl⟩ := List.mem_ofFn.1 hx
    have : (f u).natAbs ≤ 1 := by have := abs_le.1 (h u); omega
    have := Nat.size_le_size this
    show (if _ then 1 else 0 : ℕ).size + 1 + ((f u).natAbs.size + 1) + 1 ≤ 5
    split_ifs <;> simp only [Nat.size_one, Nat.size_zero] at * <;> omega
  rwa [List.length_ofFn] at this
theorem code_trapdoor (k : Digest.Family.Trapdoor treeRing) :
    code (α := digest.Trapdoor) k = code fun u : Fin 4096 => k 0 0 u := rfl
theorem trapdoor_inj (k k' : Digest.Family.Trapdoor treeRing) (e : code (α := digest.Trapdoor) k = code (α := digest.Trapdoor) k') :
    k = k' := by
  rw [code_trapdoor, code_trapdoor] at e
  have := vec_inj e
  ext c t u
  obtain rfl : c = 0 := Subsingleton.elim _ _
  obtain rfl : t = 0 := Subsingleton.elim _ _
  exact congrFun this u

theorem Proof.lends : Lends := by
  intro F J f b lose hf hl
  have name : Inj Name := ⟨fun x y e => Subtype.ext (Inj.out (α := Bytes) e)⟩
  refine ⟨⟨Inj.out (α := (Lst ⊕ Name) ⊕ Addr), fun _ _ e => List.ofFn_injective (Inj.out (α := List (Fin (2 ^ 48))) e), fun k k' e => ?_,
    Inj.out (α := Said × List Word)⟩, fun a z hz => ?_, fun (s : Said) => ?_, hl,
    fun j h (y : Said × List Word) T hT hs => ?_⟩
  · exact trapdoor_inj k k' e
  · obtain ⟨w, hw, hz⟩ := (PMF.mem_support_bind_iff _ _ _).1 hz
    obtain ⟨x, -, hz⟩ := (PMF.mem_support_bind_iff _ _ _).1 hz
    obtain rfl := (PMF.mem_support_pure_iff _ _).1 hz
    have small := (@Digest.Main.familyWorldTrapdoor treeRing Addr Addr _ (_) _ w.1 w.2 id {a} a hw (Set.injOn_id _)
      (mem_singleton_self a) (by simp)).2.2.1
    have h1 : (code a).size ≤ 66 := (bytes_size (List.ofFn a)).trans (by simp)
    have h2 := (congrArg Val.size (code_trapdoor w.1)).trans_le (vec_size _ (small 0 0))
    exact (add_le_add h1 h2).trans (by norm_num [format])
  · show (if s.Small then _ else [] : List Addr).length ≤ 2 ^ 50
    split_ifs with h
    · have := h.1; simp only [List.length_cons, List.length_map, keys]; omega
    · exact Nat.zero_le _
  · obtain ⟨s, ws⟩ := y
    have acc : Accepted (shape f) j (out (run F.asked J f b) h (s.move f lose)) := hs.1
    have sat : (shape f).level (s.move f lose).2.2 = j + 1 → ws.length ≤ 2 ^ 22 ∧
      Satisfies f (s.move f lose).2.2 (tableOf ws) := hs.2
    suffices ∀ s' : Said, s' = next F J f b lose j h.place h.trapdoor T (s, ws) →
      Win (shape f) j (out (run F.asked J f b) h (s'.move f lose)) from
      have win := this _ rfl
      ⟨win, small_size (small_of hl win.1)⟩
    rintro _ rfl
    have small : s.Small := small_of hl acc.1.1
    have named : (s.move f lose).1 = s.sub := by rw [Said.move, if_pos small]
    obtain ⟨⟨rel, tied, true', mem, lv, bad⟩, claims⟩ := id acc
    simp only [out, named] at tied bad
    have valid : (run F.asked J f b h s.sub).valid := tied.1
    unfold next
    cases hk : (s.move f lose).2.2 with
    | inner u z => exact Descent.Proof.lower acc.1 (by show (shape f).level (s.move f lose).2.2 ≠ _; rw [hk]; exact (Nat.succ_ne_zero j).symm)
    | middle x π r =>
      simp only [hk]
      have kid : (out (run F.asked J f b) h (s.move f lose)).kid = .middle x π r := hk
      rw [kid] at mem claims
      rw [hk] at sat bad
      split_ifs with level
      swap
      · exact Descent.Proof.lower acc.1 (by rw [kid]; exact fun e => level ⟨small, e⟩)
      replace level := level.2
      obtain ⟨⟨e, -, -, -, ran⟩, sz⟩ := kid_checked rel mem
      obtain ⟨pass, kind⟩ := middleFidelity f hf _ sz _ ran.2.2.2.1 _ _ ran.1 (sat level).2
      rw [← show x = _ from e] at kind
      have cls : x.pub.1 = sizeOf s.1.1.length := congrArg Prod.fst ((kid_pub rel.1 mem).trans tied.2.1)
      have cd : (decide (π.1.run.code = 1)).toNat = π.1.run.code := by
        have : π.1.run.code ≤ 1 := ran.2.2.2.1
        by_cases c : π.1.run.code = 1 <;> simp [c] <;> omega
      have same : (run F.asked J f b ⟨h.place, h.trapdoor, T, (0 : KeyLists.Salt), []⟩ s.sub).trapdoor =
          (run F.asked J f b h s.sub).trapdoor := by
        have : pairOf T s.1.1 = pairOf h.table s.1.1 := funext fun i => by
          have : T (addr (key s.1.1 i)) = h.table (addr (key s.1.1 i)) := hT _ (by
            show _ ∈ (if s.Small then _ else [] : List Addr)
            rw [if_pos small]
            by_cases hi : i < s.1.1.length
            · exact List.mem_cons_of_mem _ (List.mem_map_of_mem (key_eq hi ▸ List.getElem_mem _))
            · rw [key, List.getD_eq_default _ _ (by simpa [keys] using hi)]; exact List.mem_cons_self)
          simp only [pairOf, Streams.matrices, this]
        have this : pairOf T s.sub.list = pairOf h.table s.sub.list := this
        simp only [run, this]
      have small' (w i) : Said.Small (s.1, .inr w, ws, i) := ⟨small.1, small.2.1, small.2.2.1, (sat level).1⟩
      simp only [Said.move, Sum.elim_inr, cd, ← cls, out, small', if_true]
      generalize f.node x.pub.1 π.1.run.code (tableOf ws) = n at pass kind ⊢
      have opens : (shape f).opens n (.middle x π r) := ⟨x, π, r, rfl, kind⟩
      have law := Descent.Proof.tuples (T := parts f.entries) (tests := tests f.entries) (κ := Spot) (P := Digest.P)
      have ht := law.tie rel tied mem opens
      obtain ⟨c, hc, cb, cl⟩ := law.down pass ht opens bad (by show 1 ≤ x.level; omega)
      have iff (d) (hd : d ∈ (shape f).kids n) : refuses f (run F.asked J f b ⟨h.place, h.trapdoor, T, (0 : KeyLists.Salt), []⟩ s.sub) d ↔
          (shape f).bad (run F.asked J f b h s.sub) d = true := by
        refine Iff.trans ?_ (refuses_bad valid (subset_trans (coe_subset.2 (kid_within pass.1 hd)) ht.2.2.1))
        exact refuses_iff.trans (Iff.trans (iff_of_eq (congrArg (fun t => ¬ Costed.passes t _) same)) refuses_iff.symm)
      have few : ((shape f).kids n).length ≤ 4 := by
        rcases kind with ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩
        exacts [(by decide : 1 ≤ 4), le_rfl]
      have lt := List.findIdx_lt_length_of_exists (p := fun c => decide (refuses f (run F.asked J f b
        ⟨h.place, h.trapdoor, T, (0 : KeyLists.Salt), []⟩ s.sub) c ∧ (shape f).level c ≤ j))
        ⟨c, hc, decide_eq_true ⟨(iff c hc).2 cb, Nat.le_of_lt_succ (lt_of_lt_of_eq cl level)⟩⟩
      have got := of_decide_eq_true (List.findIdx_getElem (w := lt))
      rw [Fin.val_ofNat, Nat.mod_eq_of_lt ((lt.trans_le few).trans (by decide))]
      erw [List.getD_eq_getElem _ _ lt]
      exact ⟨pass, ht, law.acc opens (claims level), List.getElem_mem _, got.2, (iff _ (List.getElem_mem _)).1 got.1⟩

theorem Proof.writes : Writes := by
  intro F J f b lose h ⟨o, w, pair⟩ N hl hw hN weights win
  have table : tableOf ((List.range N).map fun i => Fin.ofNat _ (Ran.num (w i))) = w := funext fun i => by
    unfold tableOf
    by_cases hi : i < N
    · rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, List.getElem_range, Fin.val_ofNat,
        Nat.mod_eq_of_lt (Top.word_num _).2, (Top.word_num _).1]
    · rw [List.getD_eq_default _ _ (by simpa using hi), show w i = 0 from hw i (not_lt.1 hi)]
      simp [Fields.word]
  cases top : outerOf f o w with
  | none => exact absurd (by have := win.1; simp only [moveOf, top, Option.bind_none] at this; exact this) hl
  | some n =>
    cases found : child f o w ((keys o.list).idxOf pair.1) with
    | none => exact absurd (by have := win.1; simp only [moveOf, top, found, Option.bind_some, Option.map_none] at this; exact this) hl
    | some k =>
      rw [move_eq (y := ⟨o, w, pair⟩) top rfl found] at win
      obtain ⟨i, hi, e⟩ := List.getElem_of_mem (show k ∈ (shape f).kids n from win.2.2.2.1)
      have few : ((shape f).kids n).length ≤ 8 := by
        have pass : Passes f.entries n := win.1
        cases n with
        | wrap _ _ _ => exact (by decide : 1 ≤ 8)
        | join _ _ _ _ => exact (by decide : 4 ≤ 8)
        | outer _ _ _ ys =>
          have : ys.length ≤ 4 := pass.2.2.2.1
          show (ys.flatMap Parts.both).length ≤ 8
          simp only [List.length_flatMap, Parts.both, List.length_cons, List.length_nil, List.map_const', List.sum_replicate,
            smul_eq_mul]
          omega
      refine ⟨((o.list, o.salt, o.msg), .inl o.seen.cls, (List.range N).map fun i => Fin.ofNat _ (Ran.num (w i)),
        ⟨i, hi.trans_le few⟩), rfl, by simp, ?_⟩
      have node : outerOf f (Said.sub ((o.list, o.salt, o.msg), .inl o.seen.cls, (List.range N).map fun i =>
        Fin.ofNat _ (Ran.num (w i)), ⟨i, hi.trans_le few⟩) [o.seen.cls]) w = some n := top
      have valid : (run F J f b h o).valid := win.2.1.1
      have small : Said.Small ((o.list, o.salt, o.msg), .inl o.seen.cls, (List.range N).map fun i =>
        Fin.ofNat _ (Ran.num (w i)), ⟨i, hi.trans_le few⟩) := ⟨valid.2.1.1, fun e he =>
          ⟨(valid.2.1.2.2 _ (List.mem_map_of_mem he)).1, weights e he⟩, valid.2.2.1, by simpa using hN⟩
      simp only [Said.move, Sum.elim_inl, table, node, Option.getD_some, small, if_true]
      erw [List.getD_eq_getElem _ _ hi, e]
      exact win

theorem Proof.printedCosted : PrintedCosted := by
  intro F J f b lose Y g j P hf hl hP
  obtain ⟨X, hX⟩ : ∃ X : Finset KeyLists.Salt, ∀ σ, σ ∈ X ↔ heldWords σ ∈ Y :=
    ⟨(Set.toFinite {σ | heldWords σ ∈ Y}).toFinset, fun _ => Set.Finite.mem_toFinset _⟩
  refine ((Costed.counts _ _ (lends F J f b lose hf hl) g).2.2 _ X P hP fun h m w => ⟨w.1.1, ?a⟩).trans
    (mul_le_mul_of_nonneg_left ?b (Nat.cast_nonneg g))
  case a =>
    obtain ⟨⟨-, ⟨⟨⟨reg, -⟩, taken, -⟩, pub, -⟩, -⟩, mem⟩ := w
    have : heldWords m.1.salt ∈ Y := by
      refine (funext fun i => ?_ : _ = heldWords m.1.salt) ▸ mem
      refine (congrArg (fun p : Size × List ℕ => p.2.getD (14 + i) 0) pub).trans ?_
      exact ((pub_parts List.length_ofFn List.length_ofFn (by simp [saltOf])).1 i i.2).2.trans (held_build taken.1 i)
    rcases reg with reg | reg <;> exact ⟨_, reg, (hX _).2 this⟩
  have c : Nat.card KeyLists.Salt = 32 * 2 ^ 443 := by
    rw [Nat.card_fun, Nat.card_fin, Nat.card_fin, show 256 = 2 ^ 8 from rfl, ← pow_mul, show 32 = 2 ^ 5 from rfl, ← pow_add]
  rw [Fintype.card_eq_nat_card, show Nat.card (scheme F.asked J f b).Salt = _ from c,
    div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast (Nat.mul_le_mul_right _ (held_card Y X fun _ h => (hX _).1 h)).trans_eq (Nat.mul_assoc ..)

theorem Proof.wholeCosted : WholeCosted := fun F J f b lose U n A grow εF εK a g hf hl hA hp hg =>
  (headline F.asked J f b U n A hA).trans (add_le_add_right (Finset.sum_le_sum fun u _ => add_le_add_right
    ((enters F.asked J f b hf lose _).trans (add_le_add_right ((hg u).trans
      (Costed.descends _ _ (lends F J f b lose hf hl) grow εF εK a J g hp)) _)) _) _)

end Aggregate.Tree
