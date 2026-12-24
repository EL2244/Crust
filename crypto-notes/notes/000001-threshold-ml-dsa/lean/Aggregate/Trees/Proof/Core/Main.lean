import Aggregate.Circuit.Proof.Fidelity.OpenLaw
import Aggregate.Circuit.Proof.Fidelity.OpenPin
import Aggregate.Circuit.Proof.Fidelity.VerifierCount
import Aggregate.Flat.Statement.Rounds
import Aggregate.Flat3.Proof.Play
import Aggregate.More.Proof.Scalar
import Aggregate.Trees.Proof.CoreOpen
open Aggregate.Iop.Fidelity.Opening Aggregate.Iop.Fidelity.Transcript

/-! # The verifier of a middle proof inside a circuit: the theorems -/

open Finset hiding val
namespace Aggregate.Tree.Core
open Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot Aggregate.Iop Aggregate.Iop.Fidelity Aggregate.Iop.Fidelity.Transcript Aggregate.Iop.Fidelity.Paths Aggregate.Iop.Inner Aggregate.Iop.Inner.Open
open Aggregate.Iop.Fidelity.Walk hiding rounds val
open Aggregate.Iop.Fidelity.Top (Tied)
open Aggregate.Iop.Fields (K E4 cm)
open Aggregate.More (Pinned Linear powers middles)

variable {R : Type} [Field R] [Algebra K R] {X : Model K R} {φ : R →ₐ[K] E4} {σ : ℕ → K} {lb : R → ℕ → R}
local notation "val" => Walk.val

/-! ## The statement's words -/

/-- The machine `m` goes on as one that absorbed the words `ws` after `m₀`, with `n` words pending. -/
def Fed (X : Model K R) (m₀ : Mach K) (ws : List K) (m : Mach K) (n : ℕ) : Prop :=
  m.pend.length = n ∧ ∀ w, m.absorb X w = (m₀.absorbAll X ws).absorb X w

theorem Fed.absorb {m₀ ws m n} (h : Fed X m₀ ws m n) (hn : n < 16) (w : K) : Fed X m₀ (ws ++ [w]) (m.absorb X w) (n + 1) :=
  ⟨by simp [Mach.absorb, h.1, hn.ne], fun u => by rw [h.2, Mach.absorbAll, Mach.absorbAll, List.foldl_append]; rfl⟩

theorem Fed.boundary {m₀ ws m} (h : Fed X m₀ ws m 16) : Fed X m₀ ws (m.boundary X) 0 := by
  rw [Mach.boundary, if_pos (by rw [h.1]; omega)]
  exact ⟨rfl, fun w => by rw [← h.2]; simp [Mach.absorb, h.1, Mach.call]⟩

variable (σ) in
/-- The forms hold words, and those at the places 23 to 31 are zero, where the first has the place `a`. -/
def Said (a : ℕ) (l : List (Lc R)) : Prop :=
  (∀ x ∈ l, IsWord σ x) ∧ ∀ i, 23 ≤ a + i → a + i < 32 → i < l.length → l[i]? = some []

theorem Said.append {a l l'} (h : Said (R := R) σ a l) (h' : Said σ (a + l.length) l') : Said σ a (l ++ l') :=
  ⟨fun x hx => (List.mem_append.1 hx).elim (h.1 x) (h'.1 x), fun i h1 h2 h3 => by
    by_cases c : i < l.length
    · rw [List.getElem?_append_left c]; exact h.2 i h1 h2 c
    · rw [List.getElem?_append_right (by omega)]
      exact h'.2 _ (by omega) (by omega) (by simp at h3; omega)⟩

theorem t_words : ∀ n a, SpecT X σ (seqT (fun i => if 23 ≤ i ∧ i < 32 then do absorb X.O []; pure [] else readK X.O)
    (List.range' a n)) fun m l m' => l.length = n ∧ Said σ a l ∧
      ∀ m₀ ws j, j + n ≤ 16 → Fed X m₀ ws m j → Fed X m₀ (ws ++ l.map (vk σ)) m' (j + n)
  | 0, a => monoT (pureT _) fun _ _ _ _ h => by
    rw [h.1, h.2]; exact ⟨rfl, ⟨by simp, by simp⟩, fun _ _ _ _ h => by simpa using h⟩
  | n + 1, a => by
    have one : SpecT X σ (if 23 ≤ a ∧ a < 32 then do absorb X.O []; pure [] else readK X.O) fun m x m' =>
        Said σ a [x] ∧ m' = m.absorb X (vk σ x) := by
      split_ifs with h
      · refine monoT (bindT (Transcript.steps.absorb _) fun _ => pureT _) ?_
        rintro - _ _ _ ⟨_, _, ⟨h1, rfl⟩, rfl, rfl⟩
        exact ⟨⟨by simpa using h1, fun i _ _ hi => by simp_all⟩, rfl⟩
      · exact monoT Transcript.steps.readK fun _ _ _ _ h' => ⟨⟨by simpa using h'.1, fun i _ _ hi => by simp at hi; omega⟩, h'.2⟩
    refine monoT (bindT one fun _ => bindT (t_words n (a + 1)) fun _ => pureT _) ?_
    rintro - m _ _ ⟨x, _, ⟨h1, rfl⟩, l, _, ⟨h2, h3, h4⟩, rfl, rfl⟩
    refine ⟨by simp [h2], h1.append h3, fun m₀ ws j hj h => ?_⟩
    simpa [add_assoc, add_comm 1] using h4 _ _ _ (by omega) (h.absorb (by omega) (vk σ x))

theorem t_statement {len : ℕ} (hl : 32 ≤ len) : SpecT X σ (statement X.O len) fun m l m' =>
    l.length + 2 = len ∧ Said σ 2 l ∧ ∀ m₀ ws, Fed X m₀ ws m 2 → ∀ w, m'.absorb X w =
      (m₀.absorbAll X (ws ++ l.map (vk σ))).absorb X w := by
  let p (n : ℕ) := max (min len (16 * n)) 2
  let I (n : ℕ) (l : List (Lc R)) (m m' : Mach K) := l.length + 2 = p n ∧ Said σ 2 l ∧
    ∀ m₀ ws, Fed X m₀ ws m 2 → Fed X m₀ (ws ++ l.map (vk σ)) m' (p n % 16)
  refine monoT (bindT (joins.eachT _ (fun n m x m' => 16 * n < len → ∀ l m₁, I n l m₁ m → I (n + 1) (l ++ x) m₁ m') _
    fun n _ => monoT (bindT (t_words _ _) (Ψ := fun x m y m' => y = x ∧ m' = if 16 * n + 16 ≤ len then m.boundary X else m)
      fun x => ?_) ?_) fun _ => pureT _) ?_
  · dsimp only
    split_ifs
    · exact monoT (bindT Transcript.steps.boundary fun _ => pureT _) fun _ _ _ _ ⟨_, _, h, h'⟩ => ⟨h'.1, h'.2.trans h⟩
    · exact pureT _
  · rintro - m x _ ⟨_, m₂, ⟨h1, h2, h3⟩, rfl, rfl⟩ hn l m₁ ⟨a, b, c⟩
    simp only [p] at a c
    refine ⟨by simp only [p, List.length_append]; omega, b.append (by rwa [show 2 + l.length = max (16 * n) 2 by omega]),
      fun m₀ ws h => ?_⟩
    have := h3 _ _ _ (by omega) (c m₀ ws h)
    rw [List.map_append, ← List.append_assoc]
    split_ifs with e
    · rw [show p (n + 1) % 16 = 0 by simp only [p]; omega]
      exact Fed.boundary (by convert this using 1; omega)
    · convert this using 1; simp only [p]; omega
  rintro - m _ m' ⟨w, _, h, rfl, rfl⟩
  have all : ∀ {ns : List ℕ} {m₂ w m₃}, Thread (fun n m x m' => 16 * n < len → ∀ l m₁, I n l m₁ m → I (n + 1) (l ++ x) m₁ m')
      ns m₂ w m₃ → ∀ a n, ns = List.range' a n → 16 * (a + n) < len + 16 → ∀ l, I a l m m₂ → I (a + n) (l ++ w.flatten) m m₃ := by
    intro ns m₂ w m₃ h
    induction h with
    | nil => intro a n e _ l h; cases n <;> simp_all
    | cons h _ ih =>
      rintro a (_ | n) e hn l hI
      · simp at e
      obtain ⟨rfl, rfl⟩ := List.cons.inj e
      simpa [add_assoc, add_comm 1] using ih _ n rfl (by omega) _ (h (by omega) l m hI)
  obtain ⟨a, b, c⟩ := all h 0 _ List.range_eq_range' (by omega) [] ⟨by simp [p], ⟨by simp, by simp⟩, fun _ _ h => by simpa [p] using h⟩
  exact ⟨by simp only [p, List.nil_append] at a; omega, b, fun m₀ ws h => (c m₀ ws h).2⟩

/-! ## The rows -/

theorem suits (H : Tied X φ lb) : ∀ c ∈ Rec.sizes, Suits X c.kind (pinned c) := by
  intro c hc
  have lf : Nat.clog 2 157 = 8 ∧ Nat.clog 2 178 = 8 := by decide +kernel
  have fam : families 60 = (60 : ℕ).bitIndices.reverse ∧ families 41 = (41 : ℕ).bitIndices.reverse := by
    decide +kernel
  simp only [Rec.sizes, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl <;>
    exact ⟨⟨rfl, by simp [pinned, middles, Layout.lf, lf, Rec.Size.kind], by decide⟩, ⟨⟨rfl, rfl, rfl⟩, fam.1, by decide⟩,
      ⟨⟨rfl, rfl, rfl⟩, fam.2, by decide⟩, ⟨rfl, rfl, rfl, rfl⟩, by decide, by decide +kernel, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩,
      fun x _ => basis_ok H.word x, unfrob_ok H.word⟩

theorem vals_resize (l : List (Lc R)) {n : ℕ} (h : l.length ≤ n) :
    (resize l n).length = n ∧ vals φ σ (resize l n) = vals φ σ l := by
  refine ⟨by simp [resize]; omega, funext fun i => ?_⟩
  rw [resize, V.vals_take, V.vals_append]
  split_ifs <;> first | rfl | simp [V.vals_past φ (show l.length ≤ i by omega)]

theorem spec_all {ι α : Type} [Nonempty ι] {p : M R α} {Φ : ι → α → Prop} (h : ∀ i, Spec X σ p (Φ i)) :
    Spec X σ p fun a => ∀ i, Φ i a := fun z g => ⟨(h (Classical.arbitrary ι) z g).1, fun i => (h i z g).2⟩

theorem fresh_eq {k : Kind} (S : More.System K E4) (L : Laid k S.ly) (s1 : S.MU = 20) (s2 : S.M = 19) (s3 : k.MU = 20)
    (s4 : k.M = 19) (s5 : k.mu = 20) (s6 : k.mi = 14) (b1 : S.ty ≤ 1) {code : Lc R} (vb : val φ σ code = S.ty)
    {p rx rs : List (Lc R)} (pl : p.length = k.mu) (hl : k.lu + 6 ≤ p.length) (lx : rx.length = k.mi + 5) (ls : rs.length = 2) :
    (fun j => ((resize (logical k p) k.MU ++ resize rx k.M ++ rs ++ [code, [], [], []]).map (val φ σ)).getD j 0) =
      S.sys.stackPt (logicalPt S.ly (vals φ σ p)) (vals φ σ rx) (vals φ σ rs) := by
  obtain ⟨lg, lgl⟩ := logical_eq (φ := φ) (σ := σ) L hl
  obtain ⟨ra, rb⟩ := vals_resize (φ := φ) (σ := σ) (logical k p) (n := k.MU) (by omega)
  obtain ⟨rc, rd⟩ := vals_resize (φ := φ) (σ := σ) rx (n := k.M) (by omega)
  funext j
  rw [← V.val_nil φ (σ := σ), List.getD_map, V.val_getD, V.vals_append, V.vals_append, V.vals_append, rb, rd, lg]
  simp only [List.length_append, ra, rc, ls]
  simp only [Sys.stackPt, More.System.sys, s1, s2, s3, s4, show S.ly.mu = 20 by rw [L.eq]; exact s5,
    show S.ly.m = 19 by rw [L.eq, Layout.m, s6]]
  split_ifs <;> try first | rfl | omega
  rcases (by omega : j = 41 ∨ 42 ≤ j) with rfl | h
  · generalize S.ty = b at *; interval_cases b <;> simp [vb, bitsOf]
  · rw [bitsOf, Nat.testBit_lt_two_pow (b1.trans_lt (Nat.one_lt_two_pow (by omega)))]
    obtain ⟨j, rfl⟩ : ∃ i, j = 20 + 19 + 2 + (i + 1) := ⟨j - 42, by omega⟩
    rw [Nat.add_sub_cancel_left, V.vals_cons_succ]
    exact V.vals_replicate_nil φ 3 j

theorem core_rows : RowsStmt := by
  intro R _ _ X lb φ σ salt H Sh c hc
  have F := suits H c hc
  generalize c.kind = k at F
  generalize pinned c = y at F
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10⟩ := F.nums
  obtain ⟨s1, s2, s3, s4, s5, s6⟩ := F.stack
  let ι := ℕ × (ℕ → Fin 4 → ℕ → ℕ → E4) × List K
  let S (i : ι) := y.system i.1 i.2.1 i.2.2
  have fr (w) : SpecT X σ (front X.O k w) fun m f m' => ∀ i : ι, (∀ j, vals φ σ w j = algebraMap K E4 ((S i).stmt.getD j 0)) →
      ∃ c, Runs X (frontP (S i)) (frontSteps X φ y.ly) m c m' ∧ f.Is φ σ k (S i) c := fun u => spec_all fun i : ι =>
    plays_front (σ := σ) H (S i) F.laid rfl n9 F.unfrob w u
  have cl (tag cap f t) := spec_all fun i : ι × E4 => spec_closing (σ := σ) H Sh F salt tag cap f t (S i.1) rfl rfl i.2
  have last : SpecT X σ (fun t : Tr R => (pure (t, t) : M R _)) fun m a m' => view X σ a = m ∧ m' = m :=
    fun _ => .pure fun _ => ⟨rfl, rfl⟩
  refine spec_hintK.bind fun code => (spec_assertBits _).bind fun _ => spec_hintK.bind fun level =>
    (spec_assertMasked H.laws _ _ (by norm_num) _ (by norm_num)).bind fun _ =>
    (bindT (Transcript.steps.absorb code) (fun _ => bindT (Transcript.steps.absorb level) fun _ => bindT (t_statement n10) fun w =>
      bindT Transcript.steps.readK fun _ => bindT (Transcript.steps.readDigests _) fun cap => bindT (fr _) fun f => bindT (t_tape H n4 n5)
      fun t => bindT (liftT (cl level cap f t)) fun _ => bindT last fun _ => bindT (Transcript.steps.squeeze 7) fun _ => pureT _)
      (new X.O salt level)).bind fun r => .pure ?_
  rintro h1 ⟨_, _, ⟨wc, rfl⟩, _, _, ⟨wl, rfl⟩, w, m₁, ⟨ll, said, fed⟩, extra, _, ⟨-, rfl⟩, cap, _, ⟨cl0, -, rfl⟩, f, m₂, hf,
    t, m₃, ht, qs, _, ⟨hq, rfl⟩, lt, _, ⟨hl, rfl⟩, _, _, -, hr, -⟩ ⟨lv, hlv, hm⟩ - hb -
  have words : ∀ a ∈ one X.O :: level :: w, IsWord σ a := by
    simpa using ⟨isWord_of (k := 1) (by rw [ev_one h1, map_one]), wl, said.1⟩
  obtain ⟨b, b1, hb⟩ : ∃ b ≤ 1, Holds X σ code b := by
    rcases bit_of_sq (hb code (by simp)) with e | e
    · exact ⟨0, by omega, by norm_num, by rw [e, H.laws.wd_zero, map_zero]⟩
    · exact ⟨1, le_rfl, by norm_num, by rw [e, X.one, map_one]⟩
  have vb : val φ σ code = b := by
    rw [V.val_holds φ hb]; interval_cases b <;> simp [H.laws.wd_zero, X.one]
  have pre (ty Ms) i : vals φ σ (one X.O :: level :: w) i =
      algebraMap K E4 ((S (ty, Ms, (one X.O :: level :: w).map (vk σ))).stmt.getD i 0) := by
    show _ = algebraMap K E4 ((List.map _ _).getD i 0)
    by_cases h : i < (one X.O :: level :: w).length
    · rw [V.vals_getElem φ h, List.getD_eq_getElem _ _ (by simpa using h), List.getElem_map]
      exact V.val_of_ev φ (words _ (List.getElem_mem h))
    · rw [V.vals_past φ (not_lt.1 h), List.getD_eq_default _ _ (by simpa using h), map_zero]
  obtain ⟨_, -, -, -, rx, rs, -⟩ := hf (0, 0, _) (pre 0 0)
  have t0 := ht.1
  obtain ⟨t1, t2⟩ : t.d0.ms.length = k.b.k ∧ t.d1.ms.length = y.plan.c₁.n := by
    obtain ⟨-, -, _, _, _, _, _, _, -, -, -, a, -, b, -⟩ := ht
    exact ⟨a.1, b.1.trans F.c₁.1.1.symm⟩
  have pl : t.point.length = k.mu := by
    rw [(point_parts (φ := φ) (σ := σ) t t0 t1 t2).1, F.c₁.1.1]; omega
  clear fr cl last
  obtain ⟨-, lgl⟩ := logical_eq (φ := φ) (σ := σ) F.laid (p := t.point) (by omega)
  obtain ⟨ra, -⟩ := vals_resize (φ := φ) (σ := σ) (logical k t.point) (n := k.MU) (by omega)
  obtain ⟨rc, -⟩ := vals_resize (φ := φ) (σ := σ) f.rx (n := k.M) (by omega)
  obtain ⟨D0, D1, -⟩ := hq ((0, 0, []), 0)
  rw [hr]
  refine ⟨by simp; omega, words, ?_, fun i h2 h3 => ?_, ⟨lv, ?_, ?_, ?_⟩, by rw [Out.read, H.num_vk hb]; exact b1,
    by simp only [List.length_map, List.length_append, ra, rc, rs]; simp [s3, s4], ?_, fun i hi => ?_, fun o ho => ?_, fun Ms Row wd e hv hc hs => ?_⟩
  · simp [vk_eq (k := 1) (show ev σ (one X.O) = _ by rw [ev_one h1, map_one])]
  · obtain ⟨j, rfl⟩ : ∃ j, i = j + 2 := ⟨i - 2, by omega⟩
    simp [said.2 j (by omega) (by omega) (by omega), vk_eq (k := 0) (show ev σ ([] : Lc R) = _ by simp)]
  · by_contra h
    obtain ⟨j, hj, e⟩ := Nat.exists_ge_and_testBit_of_ge_two_pow (not_lt.1 h)
    have j64 : j < 64 := by
      by_contra c; rw [Nat.testBit_lt_two_pow (hlv.1.trans_le (Nat.pow_le_pow_right (by omega) (not_lt.1 c)))] at e; cases e
    have := congrArg (·.testBit j) hm
    simp only [Nat.testBit_and, e, Bool.true_and] at this
    revert this; interval_cases j <;> decide
  · have := congrArg (·.testBit 0) hm
    simp only [Nat.testBit_and] at this
    exact Nat.odd_iff.2 (by simpa using this)
  · exact (vk_eq hlv.2).trans (H.word _ hlv.1)
  · rw [← List.map_drop, List.drop_left' (by simp only [List.length_append, ra, rc, rs]; omega), Out.read, H.num_vk hb]; simp [vb]
  · interval_cases i <;> simp [Out.read, cl0, ht.2.1, n6, n7]
  · simp only [Out.read, List.map_append, List.map_map, List.mem_append, List.mem_map] at ho
    rcases ho with ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩
    · exact done_climbs 0 (by omega) n6 F.c₀.1.2.1.symm D0 v hv
    · exact done_climbs 1 le_rfl n7 F.c₁.1.2.1.symm D1 v hv
  simp only [Out.read, H.num_vk hb] at hv hc hs ⊢
  obtain ⟨c, run, c1, rho, -, -, τ, hτ, c2⟩ := hf (b, Ms, _) (pre b Ms)
  have start : Ran.started X (fun l => vk σ (salt l)) (vk σ level) (Fields.word b :: (level :: w).map (vk σ) ++ [vk σ extra])
      (cap.map (vk σ)) = (m₁.absorb X (vk σ extra)).digests X (2 ^ k.a.cap) (cap.map (vk σ)) := by
    rw [fed (view X σ (new X.O salt level)) [vk σ code, vk σ level] ⟨by simp [Transcript.steps.start _ _ h1 wl, Mach.absorb, Mach.init],
      fun _ => rfl⟩, Transcript.steps.start _ _ h1 wl, Ran.started, List.length_map, cl0, Nat.mul_div_cancel_left _ (by omega),
      vk_eq hb.2, H.word _ hb.1]
    simp [Mach.absorbAll]
  refine RunsQ.congr (run.after (runs_opening F ht c D0.lie D1.lie hc hs ?_)) rfl rfl start.symm rfl hl.symm
  have e := (hq ((b, Ms, (one X.O :: level :: w).map (vk σ)), τ)).2.2 t0 t1 t2 (rho.trans n8.symm) hτ
  rw [fresh_eq (S (b, Ms, (one X.O :: level :: w).map (vk σ))) F.laid s1 s2 s3 s4 s5 s6 b1 vb pl (by omega) rx rs] at hv
  rw [c2, ← c1, hv]
  exact e

/-! ## The listing -/

theorem follows_turn {M T : Type} (N : Named X φ) [Fintype K] {n} {parse : (ℕ → E4) → M} {k : M → E4 → T} :
    Follows (send M fun m => draw E4 fun r => ret (k m r)) (turn X φ n parse) :=
  .msgE fun _ => .drawE N.lawU_first fun _ => .ret _

theorem follows_rounds [Fintype K] {round : ℕ → E4 → Prot (E4 × E4)} {st : ℕ → List (Step K)}
    (h : ∀ k c, Follows (round k c) (st k)) (c : E4) : ∀ n, Follows (Keccak.rounds round c n) ((List.range n).flatMap st)
  | 0 => .ret _
  | n + 1 => by
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, ← List.append_nil (st n)]
    exact (follows_rounds h c n).bind fun _ => (h n _).bind fun _ => .ret _

theorem core_follows : FollowsStmt := by
  intro R _ _ _ X lb φ H y hy
  have N := H.named
  refine ⟨?_, fun ty Ms stmt Row wd => ?_⟩
  · have one {M n ss} {p : (ℕ → E4) → M} (hn : 0 < n) (h : ∀ o, Sound o ss) o : Sound o (turn X φ n p ++ ss) :=
      ⟨by simp [lens, Op.len]; omega, by simp, by simp, by decide, h 0⟩
    have many {f : ℕ → List (Step K)} {ss} (hf : ∀ k ss, (∀ o, Sound o ss) → ∀ o, Sound o (f k ++ ss)) (h : ∀ o, Sound o ss) :
        ∀ l : List ℕ, ∀ o, Sound o (l.flatMap f ++ ss) := fun l => by
      induction l with
      | nil => exact h
      | cons k l ih => rw [List.flatMap_cons, List.append_assoc]; exact hf _ _ ih
    have plain {ss} (h : ∀ o, Sound o ss) : ∀ n o, Sound o (plainSteps X φ n ++ ss) := fun n => by
      induction n with
      | zero => exact h
      | succ n ih => rw [plainSteps, List.append_assoc]; exact one (by omega) ih
    have rows {ss} (h : ∀ o, Sound o ss) : ∀ n o, Sound o (rowSteps X φ n ++ ss) := fun n => by
      induction n with
      | zero => exact h
      | succ n ih => rw [rowSteps, List.append_assoc]; split_ifs <;> exact one (by omega) ih
    have ask {t ss} (ht : t = 60 ∨ t = 41) (h : ∀ o, Sound o ss) o : Sound o (askSteps X φ t ++ ss) := by
      rcases ht with rfl | rfl <;> exact ⟨Nat.succ_pos _, by simp, by decide, by decide, h 0⟩
    have q : y.plan.c₀.queries = 60 ∧ y.plan.c₁.queries = 41 := by revert y; decide
    simp only [steps, frontSteps, layerSteps, List.append_assoc, List.cons_append]
    refine ⟨by omega, by simp, by simp, by decide, ?_⟩
    refine many (fun k _ => one (by unfold degree; split_ifs <;> omega)) (one (by omega) ?_) _ _
    refine many (fun _ _ h => ?_) (many (fun _ _ => one (by omega)) (fun _ => ?_) _) _
    swap
    · refine ⟨Nat.succ_pos _, by simp, by simp, by decide, rfl, rows (fun _ => ?_) _ _⟩
      refine ⟨Nat.succ_pos _, by simp, by simp, by decide, rfl, rfl, rfl, plain (fun _ => ?_) _ _⟩
      refine ⟨Nat.succ_pos _, by simp, by simp, by decide, ?_⟩
      refine ask (.inl q.1) (plain (fun _ => ?_) _) (0 + 4)
      exact ask (.inr q.2) (plain (ss := [msgE X φ 1 false first]) (fun _ => trivial) _) _
    rw [List.append_assoc]
    exact many (fun k _ h => by split_ifs <;> exact one (by omega) h) (one (by omega) h) _
  have close w (c : E4) : Follows (More.Bare.close w c) (turn X φ 5 (vec 5) ++ []) := follows_turn N
  have low i f : Follows (More.Bare.lower (E := E4) y.ly i f) _ := (follows_rounds (st := fun k => if k < 9 then turn X φ 3 triple
    else turn X φ 2 (vec 2)) (fun k c => by split_ifs <;> exact follows_turn N) _ _).bind fun _ =>
      (close _ _).bind fun _ => .ret _
  have rows (τ : ℕ → E4) : ∀ k st, Follows (More.rows τ k st) (rowSteps X φ k) := fun k => by
    induction k with
    | zero => exact fun _ => .ret _
    | succ k ih =>
      intro st; rw [More.rows, rowSteps]
      split_ifs <;> exact .msgE fun _ => .drawE N.lawU_first fun _ => ih _
  have plain low : ∀ n (h : E4) pt, Follows (Flat3.bind low n h pt) (plainSteps X φ n) := fun n => by
    induction n with
    | zero => exact fun _ _ => .ret _
    | succ n ih => exact fun _ _ => .msgE fun _ => .drawE N.lawU_first fun _ => ih _ _
  have ask g t : Follows (queries g t fun fld (γ : E4) => ret (fld, γ)) (askSteps X φ t) :=
    .skip _ (.draw _ _ _ ((law_fields H t).law (by simp)) fun _ => by
      unfold Prot.check; split_ifs
      exacts [.ret _, .refuse _])
  refine Follows.after (Follows.bind (Follows.bind ?_ fun _ => (follows_rounds (fun _ _ => follows_turn N) _ _).bind fun _ =>
    .msg _ _ fun _ => .check _ fun _ => .ret _) fun _ => .drawL (n := 2) (later := [4]) N.lawU_pair N.lawU_first fun _ => .more _ ((rows _ _ _).bind fun _ =>
      .msgE fun _ => .check _ fun _ => .drawL (later := [4, 4, 4, 4]) (N.lawU_vec 2)
        ((N.lawU_first.pair (N.lawU_vec 3)).congr fun ws _ => by simp [first, elems, List.take_take]) fun _ =>
        .more _ (.more _ (.more _ (.ret _))))) fun c => (plain _ _ _ _).after fun _ => .cap _ (Follows.after
      (.drawE N.lawU_first fun _ => .msgE fun _ => .ret _) fun _ => (ask _ _).after fun _ => .read fun _ =>
      (plain _ _ _ _).after fun _ => .msg _ _ fun _ => (ask _ _).after fun _ => .read fun _ => ?_)
  · have top : Follows (More.Bare.top (E := E4) y.ly) _ := .drawE (n := 2) N.lawU_pair fun _ =>
      (follows_rounds (st := fun k => turn X φ (degree y.ly.lu y.ly.lf k) (vec (degree y.ly.lu y.ly.lf k)))
        (fun _ _ => follows_turn N) _ _).bind
        fun _ => (close _ _).bind fun _ => .ret _
    exact (((((top.bind (low 4)).bind (low 3)).bind (low 2)).bind (low 1)).bind (low 0)).congr rfl (by
      simp only [List.append_nil, List.flatMap_cons, List.flatMap_nil, List.append_assoc])
  · rw [← List.append_nil (plainSteps X φ _ ++ _)]
    exact Follows.after ((plain _ _ _ _).bind fun _ => .msgE fun _ => .check _ fun _ => .ret _) fun _ => .ret _

theorem doomed_then {S T T' : Type} {κ : ENNReal} {k : S → Prot T} {k' : S → Prot T'}
    (h : ∀ a, Doomed κ (fun _ => True) (k a) → Doomed κ (fun _ => True) (k' a)) :
    ∀ {p : Prot S}, Doomed κ (fun _ => True) (p.bind k) → Doomed κ (fun _ => True) (p.bind k')
  | .done none, _ => trivial
  | .done (some a), d => h a d
  | .send _ _, d => fun m => doomed_then h (d m)
  | .chal _ μ _, d => le_trans (Pr_mono μ fun _ hc d' => hc (doomed_then h d')) d

theorem doomed_ground {S T T' C : Type} {κ : ENNReal} {g : ℕ} {i i' : Fintype C} {j j' : Nonempty C} {k : C → Prot T}
    {k' : C → Prot S} {f : S → Prot T'} (h : ∀ c, Doomed κ (fun _ => True) (k c) → Doomed κ (fun _ => True) ((k' c).bind f))
    (d : Doomed κ (fun _ => True) (@ground _ g C i j k)) : Doomed κ (fun _ => True) ((@ground _ g C i' j' k').bind f) := by
  obtain rfl := Subsingleton.elim i i'
  have all {A : Type} (μ : PMF A) (p : A → Prop) (_ : DecidablePred p) (π : A → C)
      (d : Doomed κ (fun _ => True) (.chal A μ fun a => check (p a) (k (π a)))) :
      Doomed κ (fun _ => True) ((Prot.chal A μ fun a => check (p a) (k' (π a))).bind f) := by
    refine doomed_then (p := .chal A μ ret) (k' := fun a => (check (p a) (k' (π a))).bind f) (fun c d' => ?_) d
    unfold Prot.check at d' ⊢
    split_ifs at d' ⊢
    exacts [h _ d', trivial]
  unfold ground draw at d ⊢
  exact all _ _ _ _ d

theorem core_doomed : DoomedStmt := by
  intro y hy ty Ms stmt Row wd ws hl
  have h := More.Proof.middleRounds y hy ty Ms stmt _ hl
  have hd : y.plan.direct = false := (by decide : ∀ y ∈ middles, y.plan.direct = false) y hy
  have e : More.middle cm (y.system ty Ms stmt) y.plan y.cols (fun x => wd (ws 0 x)) = (frontP (y.system ty Ms stmt)).bind
      (More.opening cm y.plan (More.families _) (More.families _) (wordE E4 (range y.cols) fun x => wd (ws 0 x))) := by
    rw [More.middle, frontP, bind_bind]; rfl
  rw [e] at h
  rw [middleQ, Flat3.tree_after]
  refine doomed_then (fun c h => ?_) h
  simp only [openingQ, Flat3.tree_after, Iop.tree, bind_bind]
  refine doomed_then (fun o h m => ?_) h
  have h := h fun x j => Ran.e4 fun l => wd (m.1 x) (4 * j + l)
  simp only [hd, Bool.false_eq_true, if_false] at h
  refine doomed_then (p := draw E4 ret) (fun z h v => ?_) h
  have h := h v
  beta_reduce at h ⊢
  rw [show ∀ (a : E4 × E4) (f : _ → Prot Unit), (ret a).bind f = f a from fun _ _ => rfl, queries]
  refine doomed_ground (fun d h => ?_) h
  simp only [Prot.ret, Prot.bind, Fin.is_lt, dif_pos, Function.update_self, Function.update_of_ne zero_ne_one]
  have e (x) : wordE E4 (range y.cols) (fun x => wd (ws 0 x)) x =
      fun j => if j < y.cols then algebraMap K E4 (wd (ws 0 x) j) else 0 := funext fun j => by simp [wordE]
  simp only [More.queried, More.families, e] at h
  refine doomed_then (fun o' h fin => ?_) h
  have h := h fin
  beta_reduce at h ⊢
  rw [queries]
  refine doomed_ground (fun d' h => ?_) h
  simp only [Prot.bind, Fin.is_lt, dif_pos]
  refine doomed_then (fun a h _ => ?_) h
  simp only [More.queried, Prot.check] at h ⊢
  split_ifs at h ⊢
  exacts [h, trivial]

end Aggregate.Tree.Core
