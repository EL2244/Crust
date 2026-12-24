import Refine.GlazeNamed.Proof.Carried.StartText
/-! # The pool after Pool1, and the test of the request -/
noncomputable section
namespace Refine.Glaze.Play
open Rust Classical Function MeasureTheory
open Common (Bytes Fq q Prog Two Out Dig Pad Pair Seed fixed lawWith call sample)
open Common.Threshold (Command Forgery Adversary Config Log)
open Common.KeyOnly (Public)
open Fips204 (R)
open Mldsa (read)
open _root_.JointTest (Chal Rules)
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting Series Shape
variable {Y : Setup} {g : Y.Tables} (i : Party Y.ρ) (u : Streams.Supply (Γ := Y.G) Y.N) (s : Y.Inner) (id : B32)
  (S : Finset (Party Y.ρ)) (B : Order Y.G)

theorem live_start {X : Outer} {φ} (hX : ReadsAll X g φ B) (d t₀) (w) {f : ℕ → Front} {t : Notes Y} (H' sh)
    (hf : ∀ b, fixed (argued g) ((blockAt g i u s id S B b).commit (Γ := Y.G) (id, i, b)) = .pure (f b))
    (fits : ∀ n < B.size, (entryAt i u s S B n).1.Fits) (drawn : ∀ n < B.size, ∃ f a j, Sample.fix f a = some (fixedAt i u s S B n, j))
    (h1 : (i, id) ∉ t.ready) (h2 : ∀ b, (id, i, b) ∉ t.retired) :
    let m := madeOf g id i B.shape (leafAt g i u s id S B w) (blockAt g i u s id S B) f u.salts
    Live g H' i S B t (joined g i u s id S B w m, sh) id { set := S, order := B } (round₂ g i u s id S B w m) m
      (poolAt (g := g) i u s id S B w f (programsFor X d i S B t₀).H) := by
  intro m
  generalize hH : (programsFor X d i S B t₀).H = H
  have other {l : String} (h : l ≠ "glaze/commit") : H l = X.H l := hH ▸ other_stream X d i S B t₀ h
  have hT (l r) : str (argued g (.tree l r)) = node H (str l) (str r) := by
    rw [node, other (by decide)]; exact hX.gives (.inl (.inr (.inr (.tree l r))))
  let L := ((List.range B.blocks).map fun b => str (widen (f b).digest)) ++ (List.range (B.size)).map fun n =>
    str (widen (argued g (.entries (id, i, n / B.K) (n % B.K) (m.leaf n).1 (u.salts n))))
  have len : L.length = B.blocks + B.size := by simp only [L, List.length_append, List.length_map, List.length_range]
  have tree := levels_grown hT L (poolLeaves B.blocks B.size (fun b => (f b).digest) fun n => argued g (.entries (id, i, n / B.K) (n % B.K)
      (fun c => (leafAt g i u s id S B w n).entries c - held (blockAt g i u s id S B (n / B.K)).col c.1) (u.salts n))) (fun a ha => by
    rw [len] at ha
    rw [getElem!_pos L a (len ▸ ha), poolLeaves]
    split
    · rename_i c
      rw [List.getElem_append_left (by simpa only [List.length_map, List.length_range] using c), List.getElem_map, List.getElem_range]
    · rename_i c
      have c' : a - B.blocks < B.size := by omega
      rw [dif_pos c', List.getElem_append_right (by simpa only [List.length_map, List.length_range, not_lt] using c), List.getElem_map,
        List.getElem_range]
      rw [show ((List.range B.blocks).map fun b => str (widen (f b).digest)).length = B.blocks by rw [List.length_map, List.length_range]]
      simp only [m, madeOf]
      rw [if_pos c']) fun a ha => by
    rw [len] at ha
    rw [poolLeaves, dif_neg (by omega), dif_neg (by omega)]
  rw [len] at tree
  have rl {α : Type} (n : ℕ) (F : ℕ → α) : ((List.range n).map F).length = n := by rw [List.length_map, List.length_range]
  have st (b) (hb : b < B.blocks) : (List.replicate B.blocks Block.fresh)[b]! = .fresh := by
    rw [getElem!_pos _ b (by rwa [List.length_replicate]), List.getElem_replicate]
  refine ⟨⟨rfl, rfl, rfl, rfl⟩, ⟨rl _ _, rl _ _, rl _ _, rl _ _, List.length_replicate⟩, ⟨tree.1.symm, ?_, ?_, rfl, rfl⟩, fun n hn => ⟨tree.2 n hn, grown_length ..⟩,
    fun c => (c rfl).elim, rfl, nofun, ⟨rfl, ⟨nofun, nofun⟩, ⟨nofun, fun c => (h1 c).elim⟩⟩, fun _ => st, fun b c => (h2 b c).elim,
    fun b hb => ?_⟩
  · show _ = digest H _ _
    rw [digest, stream, other (by decide)]; exact hX.gives (.inl (.inr (.inl (.inr (.tossCommit id i _)))))
  · show _ = digest H _ _
    rw [digest, stream, other (by decide)]; exact hX.gives (.inl (.inr (.inl (.inr (.checkCommit id i _)))))
  have hb : b < B.blocks := hb
  rw [show (poolAt (g := g) i u s id S B w f H).state[b]! = .fresh from st b hb]
  have lt (k) (hk : k < B.K) : b * B.K + k < B.size := by show _ < B.blocks * B.K; nlinarith
  have dv (k) (hk : k < B.K) : (b * B.K + k) / B.K = b := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hk, Nat.zero_add]
  refine ⟨⟨u.seeds b, f b, range_at _ hb, if_pos hb, hf b, range_at _ hb, fun k hk => ?_⟩, fun k hk => ?_⟩
  · simp only [m, madeOf, if_pos (lt k hk), dv k hk]; rfl
  · have e : (poolAt (g := g) i u s id S B w f H).fixed[b * B.K + k]! = fixedAt i u s S B (b * B.K + k) := range_at _ (lt k hk)
    refine ⟨(range_at (fun n => coin ((round₁ g i s id S B w).coins n)) (lt k hk)).symm, ?_, (entryAt i u s S B (b * B.K + k)).1,
      (entryAt i u s S B (b * B.K + k)).2, ?_, rfl, fits _ (lt k hk), if_pos (lt k hk), e, e ▸ drawn _ (lt k hk)⟩
    · simp only [m, madeOf, if_pos (lt k hk)]; exact range_at _ (lt k hk)
    · simp only [joined, if_true]
      exact if_pos (lt k hk)

theorem admit_none {O Γ κ} {σ : Signer} (h : σ.coins = none) (m seed) : ∃ e, σ.start O Γ κ m seed = some (.error e, σ) := by
  unfold Signer.start
  rcases e : admit O Γ κ σ m with x | ⟨id, set, b, c⟩
  · exact ⟨x, rfl⟩
  · obtain ⟨-, -, -, -, -, -, -, -, -, held, a, -⟩ := admit_ok e
    rw [h] at a; cases a
theorem admit_text {a : Seat Y} {b file} (X : Outer) (hρ : Y.ρ ∈ rows) (hr : Y.Δ.OnRows) (d t₀) (hi : HasSigner i a) (hB : b < 2 ^ 16) (pos : 0 < b)
    {σ : Signer} {c : List Coin} (e : B = a.order b file) (cl : c.length = B.size) (last : σ.last ≠ some (str id))
    (hc : σ.coins = some ⟨str id, (keyFor X d i a.1 B).set, i, (keyFor X d i a.1 B).group, (Y.numbers X d.1 B).chain, (Y.numbers X d.1 B).far,
      (Y.numbers X d.1 B).tag, c⟩) :
    admit (programsFor X d i a.1 B t₀) (Y.numbers X d.1 B) (keyFor X d i a.1 B) σ
      (str id ++ two a.1.card ++ (across (G := Y.G) a.1 (two ·)).flatten ++ two b) = .ok (str id, across (G := Y.G) a.1 (·.val), b, c) := by
  have K := row_facts hρ
  have K' : 2 ≤ B.K := (row_facts (hr B.row)).1
  obtain ⟨-, mem, r, er, card', -, cen, inl, ins⟩ := hi
  obtain rfl : B.row = r := by rw [e, Seat.order, Option.mem_def.1 er]; rfl
  have card : a.1.card < 2 ^ 16 := ((Finset.card_le_univ a.1).trans (Fintype.card_fin _).le).trans_lt K.2.1
  have nums : (across (G := Y.G) a.1 (two ·)).map number = across (G := Y.G) a.1 (·.val) := by
    rw [across_map]
    exact across_congr fun j _ => by rw [two, number_le, Nat.mod_eq_of_lt ((j.isLt.trans K.2.1).trans_eq (by norm_num))]
  unfold admit
  simp only [ex_bind, need_ok, orElse_ok, ex_pure, exists_const]
  refine ⟨(str id, across (G := Y.G) a.1 (·.val), b), Parse.all_ok.2 ?_, ⟨?_, fun j hj => ?_⟩, rfl, ?_, ⟨rfl, rfl⟩, mem_across.2 ⟨i, mem, rfl⟩, _, hc,
    ⟨rfl, rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, cl.trans (by rw [e]; rfl), Nat.mul_ne_zero pos.ne' (by show B.K ≠ 0; omega), last⟩, rfl⟩
  · simp only [Parse.bind_some, Parse.guard_some, Parse.pure_some, Prod.mk.injEq, List.append_assoc]
    refine ⟨_, _, Honest.take_app (str_length id), _, _, Honest.two_app card, (), _, ⟨card', rfl⟩, _, _,
      Honest.many_app (across_length _) fun b hb => ?_, b, [], ?_, ⟨rfl, nums, rfl⟩, rfl⟩
    · obtain ⟨j, -, rfl⟩ := mem_across.1 hb; exact Honest.two_length _
    · simpa only [List.append_nil] using Honest.two_app (s := []) hB
  · exact List.pairwise_map.2 ((List.pairwise_lt_finRange _).filter _)
  · obtain ⟨j, -, rfl⟩ := mem_across.1 hj; exact j.isLt
  · refine ⟨?_, rfl, rfl, rfl, rfl, List.length_ofFn, List.length_ofFn, rfl, Int.natCast_pos.2 K.2.2.1, Int.ofNat_lt.2 K.2.2.2,
      ⟨inl, (across_length _).trans card', ins⟩, rfl, ?_, rfl⟩
    · rw [digest, stream, other_stream X d i a.1 B t₀ (by decide)]; rfl
    · show (B.sn.map nameBytes).isSome = decide ((Y.Δ.row B.row).dev₀ ≠ 0)
      rw [Bool.eq_iff_iff, decide_eq_true_iff]
      refine Iff.trans ?_ cen
      rw [e]; simp [Order.sn, Seat.order]
theorem take_support {z : Ideal Y.G} {r} (h : r ∈ (ideal₂ (Γ := Y.G) (· ∈ Y.C) (some i) (.take id S B) z).support) :
    r = (none, z) ∨ ∃ p v, z.coins id = some p ∧ p.order = B ∧ i ∉ p.taken ∧
      r = (some (v · i), { z with coins := update z.coins id (some { p with taken := insert i p.taken, shares := some v }) }) := by
  unfold ideal₂ at h
  rcases e : z.coins id with _ | p <;> simp only [e] at h
  · exact .inl ((PMF.mem_support_pure_iff _ _).1 h)
  split at h
  · rename_i c
    obtain ⟨v, -, hv⟩ := (PMF.mem_support_bind_iff _ _ _).1 h
    exact .inr ⟨p, v, rfl, c.2.1, c.2.2.2, (PMF.mem_support_pure_iff _ _).1 hv⟩
  · exact .inl ((PMF.mem_support_pure_iff _ _).1 h)
theorem take_again {z : Ideal Y.G} (h : Took z i id) : ideal₂ (Γ := Y.G) (· ∈ Y.C) (some i) (.take id S B) z = .pure (none, z) := by
  obtain ⟨p, e, c⟩ := h
  unfold ideal₂
  simp only [show z.coins id = some p from e]
  exact if_neg fun a => a.2.2.2 c

end Refine.Glaze.Play
