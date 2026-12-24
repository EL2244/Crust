import Refine.Glaze.Proof.Carried.Plain
import Refine.Glaze.Proof.Game.Fair
import Refine.Glaze.Proof.Game.EarlyBase
/-! # Shared facts for steps on one block -/
noncomputable section
namespace Refine.Glaze.Play
open Rust Classical Function MeasureTheory
open Common (Bytes Fq q Prog Two Out Dig Pad Pair Seed fixed lawWith call sample)
open Common.Threshold (Command Forgery Adversary Config Log)
open Common.KeyOnly (Public)
open Fips204 (R)
open Mldsa (read)
open _root_.JointTest (Chal Rules)
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting Series number
variable {Y : Setup} {K : Calls Y} {g : Y.Tables} {pub : Public × Pair} {dealt : Party Y.ρ → Public × Ledger Y.G × Vault Y.G}
  {s : Hosted Y} {t : Notes Y} {c : Config Y.S} {i : Party Y.ρ} {S : Finset (Party Y.ρ)}

instance kitOf (Y : Setup) : Kit Y.G := ⟨(routine Y.ρ Y.shape).draws, fun x => fn x.direction, fun x => (x.rho, fn x.g), fun r w => Turns r w.word⟩
theorem couple_bind {γ A B D : Type} (μ : PMF γ) {x : γ → PMF A} {y : γ → PMF B} {f : D → A} {f' : D → B} {P : D → Prop}
    (h : ∀ a ∈ μ.support, ∃ p : PMF D, x a = p.map f ∧ y a = p.map f' ∧ ∀ d ∈ p.support, P d) :
    ∃ p : PMF D, μ.bind x = p.map f ∧ μ.bind y = p.map f' ∧ ∀ d ∈ p.support, P d := by
  obtain ⟨a₀, h₀⟩ := μ.support_nonempty
  choose q hq using h
  let q' (a : γ) := if c : a ∈ μ.support then q a c else q a₀ h₀
  have same {E : Type} {u v : γ → PMF E} (e : ∀ a ∈ μ.support, u a = v a) : μ.bind u = μ.bind v := by
    ext z
    refine tsum_congr fun a => ?_
    by_cases c : a ∈ μ.support
    · rw [e a c]
    · simp [(PMF.apply_eq_zero_iff _ _).2 c]
  refine ⟨μ.bind q', ?_, ?_, fun d hd => ?_⟩
  · rw [PMF.map_bind]; exact same fun a c => by simp only [q', dif_pos c]; exact (hq a c).1
  · rw [PMF.map_bind]; exact same fun a c => by simp only [q', dif_pos c]; exact (hq a c).2.1
  · obtain ⟨a, c, e⟩ := (PMF.mem_support_bind_iff _ _ _).1 hd
    simp only [q', dif_pos c] at e
    exact (hq a c).2.2 d e
theorem couple_pure {A B D : Type} {x : PMF A} {y : PMF B} {f : D → A} {f' : D → B} {P : D → Prop} (d : D) (h : x = .pure (f d))
    (h' : y = .pure (f' d)) (hd : P d) : ∃ p : PMF D, x = p.map f ∧ y = p.map f' ∧ ∀ d ∈ p.support, P d :=
  ⟨.pure d, by rw [h, PMF.pure_map], by rw [h', PMF.pure_map], fun a ha => by rwa [(PMF.mem_support_pure_iff _ _).1 ha]⟩
theorem overTail_const {α : Type} {T : Flow → Option α} {v} (h : ∀ f, T f = v) : overTail T = .pure v := by
  have e : (fun w => flows {f | T f = w}) = PMF.pure v := funext fun w => by
    rw [PMF.pure_apply]
    split
    · rename_i c
      rw [show {f | T f = w} = Set.univ from Set.eq_univ_of_forall fun f => (h f).trans c.symm, measure_univ]
    · rename_i c
      rw [show {f | T f = w} = ∅ from Set.eq_empty_of_forall_notMem fun f a => c (a.symm.trans (h f)), measure_empty]
  have hs : HasSum (fun w => flows {f | T f = w}) 1 := e ▸ (PMF.pure v).2
  exact (dif_pos hs).trans (PMF.ext fun w => congrFun e w)

theorem Live.put {st st' : Y.S.State} {id h r m p} (L : Live g i S t st id h r m p) {b x y} (hb : b < p.blocks) (ht : p.toss.isSome)
    (nr : (id, i, b) ∉ t.retired) (k1 : st'.1.1.1.1 = st.1.1.1.1) (k2 : st'.1.1.1.2.2.key = st.1.1.1.2.2.key) (h1 : st'.2.listed = st.2.listed)
    (h2 : ∀ b' ≠ b, st'.1.1.1.2.2.seed (id, b') = st.1.1.1.2.2.seed (id, b'))
    (h3 : ∀ b' ≠ b, ∀ k < Y.ρ.K, st'.2.drawn (id, b' * Y.ρ.K + k) = st.2.drawn (id, b' * Y.ρ.K + k))
    (hs : AtStage g i (Y.Δ.shape (Y.Δ.rest st.1.1.1.2.2.key S i)) p id r st'.1.1.1.2.2 st'.2 m st.1.1.1.1 False b x y) :
    Live g i S t st' id { h with stage := update h.stage b y } r m (p.put b x) := by
  have len : b < p.state.length := L.lengths.2.2.2.2 ▸ hb
  refine ⟨L.named, ⟨L.lengths.1, L.lengths.2.1, L.lengths.2.2.1, L.lengths.2.2.2.1, (List.length_set ..).trans L.lengths.2.2.2.2⟩, L.own,
    L.paths, L.lines, ?_, L.sent, L.tag, fun e => ?_, fun b' a => ?_, fun b' hb' => ?_⟩
  · have := L.link
    show Linked (p.put b x) r p.link
    cases e : p.link <;> rw [e] at this <;> exact this
  · rw [show p.toss = none from e] at ht; cases ht
  · rw [History.put_other p fun z : b = b' => nr (by rw [z]; exact a)]; exact L.retired b' a
  · rw [k1, k2]
    by_cases e : b = b'
    · subst e
      rw [History.put_same p len]
      show AtStage _ _ _ _ _ _ _ _ _ _ _ _ _ (update h.stage b y b)
      rw [update_self, eq_false nr]
      revert hs; cases x <;> cases y <;> exact fun a => a
    · rw [History.put_other p e]
      show AtStage _ _ _ _ _ _ _ _ _ _ _ _ _ (update h.stage b y b')
      rw [update_of_ne (Ne.symm e)]
      have := L.stages b' hb'
      have v := h2 b' (Ne.symm e)
      have d := h3 b' (Ne.symm e)
      have D (l) (a : Sampled id st.2 b' l) : Sampled id st'.2 b' l := fun k hk => by rw [d k hk]; exact a k hk
      have Q (a : Stored g i (Y.Δ.shape (Y.Δ.rest st.1.1.1.2.2.key S i)) p id r st.2 m b') :
          Stored g i (Y.Δ.shape (Y.Δ.rest st.1.1.1.2.2.key S i)) (p.put b x) id r st'.2 m b' := by
        unfold Stored at a ⊢; rw [h1]; exact a
      revert this
      cases p.state[b']! <;> cases h.stage b' <;> try exact fun a => a
      · exact Q
      · exact fun a => ⟨Q a.1, D _ a.2.1, a.2.2.1, v ▸ a.2.2.2⟩
      · exact fun a => ⟨Q a.1, D _ a.2.1, a.2.2⟩
      · exact fun a => ⟨Q a.1, D _ a.2.1, a.2.2⟩
      · rintro ⟨rfl, a1, a2, a3, a4, a5⟩
        exact ⟨rfl, a1, a2, a3, a4, by rwa [d _ (Fin.isLt _)]⟩
/-- The own place, and the facts on the size of a noted pool. -/
theorem Live.place {st : Y.S.State} {id h r m p} (L : Live g i S t st id h r m p) (hi : HasSigner i S) :
    p.set.length = S.card ∧ At (G := Y.G) S p.place i := by
  have n : p.set.length = S.card := by rw [L.named.2.1, across_length]
  have mem : i.val ∈ p.set := by rw [L.named.2.1]; exact mem_across.2 ⟨i, hi.2.1, rfl⟩
  have lt := List.idxOf_lt_length_of_mem mem
  refine ⟨n, at_of_val (by rw [L.named.2.2.1, ← n]; exact lt) ?_⟩
  rw [← L.named.2.1, L.named.2.2.1, getElem!_pos p.set _ lt, List.getElem_idxOf]
theorem rows_K {ρ : Row} (h : ρ ∈ rows) : 0 < ρ.K ∧ ρ.N < 2 ^ 16 := by
  revert ρ; decide
theorem shake_take {X : Outer} {φ B} (h : ReadsAll X g φ B) (y : Bytes) : Common.take 64 (g (.inl (.inl y))) = read (X.shake y) 0 64 := by
  have e : str (g (.inl (.inl y))) = read (X.shake y) 0 256 := h.gives (.inl (.inl y))
  rw [Common.take, show List.ofFn (g (.inl (.inl y))) = _ from e]
  refine List.ext_getElem (by rw [List.length_take, Honest.read_length, Honest.read_length]; rfl) fun j _ _ => ?_
  simp only [Mldsa.read, List.getElem_take, List.getElem_ofFn]
/-- A stream under another label than that of Commit is that of the hash. -/
theorem stream_other (X : Outer) (d i S f) {l : String} (h : l ≠ "glaze/commit") (x) :
    stream (programsFor (Y := Y) X d i S f).H l x = stream X.H l x := funext fun n => if_neg fun a => h a.1

end Refine.Glaze.Play
