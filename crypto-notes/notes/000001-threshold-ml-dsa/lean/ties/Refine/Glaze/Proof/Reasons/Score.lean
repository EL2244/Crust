import Refine.Glaze.Proof.Reasons.Yield
import Refine.Glaze.Proof.Carried.Early.Score
import Refine.Glaze.Proof.Honest.Block
/-! # Reasons in Score -/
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
variable {Y : Setup}
attribute [local irreducible] Yields

theorem keep_refuses {σ α : Type} {s s' : σ} {x : Run (α × σ)} {e} (h : Run.keep s x = some (.error e, s')) : Honest.Refuses x e := by
  obtain ⟨u, e3, w⟩ := Option.map_eq_some_iff.1 h
  rcases u with u | ⟨_, _⟩ <;> cases w
  exact e3
/-- The reader of a request for Score passes on bytes of the right length alone. -/
theorem score_parse (n : ℕ) (m : Bytes) : let x := Parse.all (do pure (← Parse.take 32, ← Parse.num 2, ← Parse.many 32 n)) m
    (m.length ≠ 34 + 32 * n → x = .error .malformed) ∧ (m.length = 34 + 32 * n → ∃ seeds, x = .ok (m.take 32, blockIn m, seeds) ∧
      seeds.length = n ∧ (∀ b ∈ seeds, b.length = 32) ∧ m.drop 34 = seeds.flatten) := by
  intro x
  have ok {id b seeds} (e : x = .ok (id, b, seeds)) : id.length = 32 ∧ b < 2 ^ 16 ∧ seeds.length = n ∧ (∀ b ∈ seeds, b.length = 32) ∧
      m = id ++ two b ++ seeds.flatten := by
    have sh := Parse.all_ok.1 e
    simp only [Parse.bind_some, Parse.pure_some, Prod.mk.injEq] at sh
    obtain ⟨_, _, a1, _, _, a2, _, _, a3, ⟨rfl, rfl, rfl⟩, -⟩ := sh
    exact ⟨(Parse.take_le a1).1, Parse.num_lt a2, (Parse.many_shape a3).1, (Parse.many_shape a3).2.1, score_request e⟩
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rcases e : x with y | ⟨id, b, seeds⟩
    · unfold x Parse.all at e
      split at e <;> cases e
      rfl
    · obtain ⟨a, -, c, d, f⟩ := ok e
      exact (h (by rw [f, List.length_append, List.length_append, a, Honest.flatten_length _ d, c, two, le_length]; ring)).elim
  · let seeds := (List.range n).map fun j => (((m.drop 34).take (n * 32)).drop (32 * j)).take 32
    have e : x = .ok (m.take 32, blockIn m, seeds) := by
      refine Parse.all_ok.2 ?_
      simp only [Parse.bind_some, Parse.pure_some]
      refine ⟨_, _, Parse.take_some.2 ⟨by omega, rfl, rfl⟩, _, _, Parse.map_some.2 ⟨_, Parse.take_some.2 ⟨by simp; omega, rfl, rfl⟩, rfl⟩, seeds, [],
        Parse.map_some.2 ⟨_, Parse.take_some.2 ⟨by simp; omega, rfl, ?_⟩, by rw [List.drop_drop]⟩, rfl, rfl⟩
      simp; omega
    obtain ⟨a, -, c, d, f⟩ := ok e
    refine ⟨seeds, e, c, d, ?_⟩
    rw [f, List.drop_left' (by rw [List.length_append, a, two, le_length])]
theorem cut_at {S : Finset (Party Y.ρ)} {n : ℕ} (f : Party Y.ρ → Fin n → Fin 256) {j} (hj : j ∈ S) :
    cut n ((across (G := Y.G) S fun j => str (f j)).flatten.drop (n * (across (G := Y.G) S (·.val)).idxOf j.val)) = f j := by
  have mem : j.val ∈ across (G := Y.G) S (·.val) := mem_across.2 ⟨j, hj, rfl⟩
  have il := List.idxOf_lt_length_iff.2 mem
  have at' : At (G := Y.G) S ((across (G := Y.G) S (·.val)).idxOf j.val) j :=
    at_of_val (by simpa using il) (by rw [getElem!_pos (across (G := Y.G) S (·.val)) _ il, List.getElem_idxOf])
  have := Honest.chunk (w := n) (across (G := Y.G) S fun j => str (f j)) _ (fun b hb => by obtain ⟨_, -, rfl⟩ := mem_across.1 hb; simp)
    (by simpa using at'.lt)
  rw [← getElem!_pos, at'.get] at this
  rw [← List.take_append_drop n (List.drop _ _), this, cut_app]

theorem yields_steer {g : Y.Tables} (k : Public) (mu : Bytes) (w : Pad 10) : Yields g (do
    let y ← Common.each 64 fun n => hashed (mu ++ Common.w1Encode (Y.rules.high k w n))
    (fun c => (Y.rules.pick k w c).map c) <$> JointTest.challenges (fun ct => hashed (.ofFn ct)) y) (picked g k mu w) := by
  let y (j : Fin 64) : Out := g (.inl (.inl (mu ++ Common.w1Encode (Y.rules.high k w j))))
  refine Yields.next y (Yields.each y fun j => Yields.look _) (Yields.over (fun j => Common.sampleInBall (g (.inl (.inl (.ofFn (JointTest.seedOf (y j))))))) ?_ ?_)
  · rw [JointTest.challenges]
    exact Yields.each _ fun j => Yields.over _ (Yields.look _) rfl
  · simp only [picked, y]

theorem sees_score : Sees (· matches .score _) := by
  intro Y K g pub dealt s t c hg keys h i S x hx hi p hp a sh seed f y σ' e
  obtain ⟨m, rfl⟩ : ∃ m, x = .score m := by cases x <;> first | exact ⟨_, rfl⟩ | cases hx
  obtain ⟨id, hd, r, md, z, rs, sz, big⟩ := h.living hi hp
  have X := K.reads g 0 hg
  obtain ⟨K0, -⟩ := rows_K keys.row
  set O := programsFor (K.X g 0) (dealt i) i S f
  set Γ := Y.numbers (K.X g 0) (dealt i).1
  simp only [Request.call, Signer.step, Signer.onPool, show (s.signers i S).pool = _ from hp] at e
  obtain ⟨⟨y', p'⟩, e2, w⟩ := Option.map_eq_some_iff.1 e
  clear e
  cases w
  have parse := score_parse p.set.length m
  have sb := sh.state.2 (blockIn m)
  have typed (len : m.length = 34 + 32 * p.set.length) : ∃ sd : Party Y.ρ → B32, Parse.all (do
      pure (← Parse.take 32, ← Parse.num 2, ← Parse.many 32 p.set.length)) m = .ok (m.take 32, blockIn m, across (G := Y.G) S fun j => str (sd j)) ∧
      ∀ j ∈ S, cut 32 (m.drop (34 + 32 * a.set.idxOf j.val)) = sd j := by
    obtain ⟨seeds, e, n, wl, d⟩ := parse.2 len
    obtain ⟨sd, rfl⟩ := exists_strs (G := Y.G) (S := S) (n.trans z.card) wl
    exact ⟨sd, e, fun j hj => by rw [← List.drop_drop, d, sh.named.2.1, z.named.2.1, cut_at sd hj]⟩
  have held {drawn bd} (hb : blockIn m < p.blocks) (hs : p.state[blockIn m]! = .bound drawn bd) (h0 : bd.picks = []) : ∃ w, bd.sums = padded (G := Y.G) w := by
    have st := z.stages _ hb
    rw [hs] at st
    revert st
    cases hd.stage (blockIn m) <;> intro st <;> first | exact st.elim | exact ⟨_, st.2.2.2.2.2.2⟩ | exact (st.2.2.1 h0).elim
  have small (hb : blockIn m < p.blocks) : blockIn m < 2 ^ 16 := by nlinarith
  have ia : cut 32 a.id = id := by rw [sh.named.1, z.named.1, cut_str]
  rcases History.keep_inv e2 with ⟨x, rfl, ep⟩ | ⟨out, rfl, run⟩
  · obtain rfl : p = p' := ep.symm
    refine ⟨fun x' w => ?_, some a, .pure _, .some sh⟩
    cases w
    have ref := keep_refuses e2
    unfold Pool.score at ref
    rw [reason, sh.named.2.1]
    split
    · rename_i len
      rw [parse.1 len] at ref
      cases ref; exact Yields.pure _
    rename_i len
    obtain ⟨sd, e1, cs⟩ := typed (not_not.1 len)
    rw [e1, Honest.lift_bind] at ref
    rw [sh.names]
    rw [sh.named.2.1] at cs
    rcases en : p.names (m.take 32) (blockIn m) with u | _
    · simp only [en] at ref
      cases ref
      exact Yields.of_eq (Honest.err_need.1 en).2
    obtain ⟨e3, hb⟩ := History.need_ok.1 en
    simp only [en, Honest.lift_bind] at ref
    revert sb ref
    rcases a.state[blockIn m]! with _ | _ | ⟨d, u⟩ | _ | _ <;> rcases hs : p.state[blockIn m]! with _ | _ | ⟨drawn, bd⟩ | _ | _ <;> intro sb ref <;>
      first | exact sb.elim | (cases ref; exact Yields.pure _) | skip
    have nil := SameBound.nil sb
    obtain ⟨u1, u2, u3, u4, u5, u6⟩ := u
    rcases u5 with _ | ⟨_, _⟩
    swap
    · simp only [need, if_neg (nil.not.1 nofun)] at ref
      cases ref; exact Yields.pure _
    have h0 := nil.1 rfl
    obtain ⟨w, hw⟩ := held hb hs h0
    have made : (List.range p.set.length).map (fun l => padCommit O.H (m.take 32) p.set[l]! (blockIn m) (across (G := Y.G) S fun j => str (sd j))[l]!) =
        across (G := Y.G) S fun j => str (g (.inl (.inr (.inl (.inl (.padCommit id j (blockIn m) (sd j))))))) := by
      rw [z.card]
      refine range_across (G := Y.G) (S := S) fun l j a => ?_
      rw [z.named.2.1, a.get, a.get, e3, z.named.1, padCommit, digest, stream_other _ _ _ _ _ (by decide)]
      exact (X.gives (.inl (.inr (.inl (.inl (.padCommit id j _ (sd j)))))) (small hb)).symm
    have oe := opened_eq (i := i) (S := S) X (dealt i) f (dealt i).1 (id := id) (small hb) w sd
    rw [← z.named.1, ← z.named.2.1, ← hw, ← e3] at oe
    have res := Yields.missed (g := g) (S := S) (p := a) (commits := u4) (made := fun j => look₁ (.padCommit (cut 32 a.id) j (blockIn m)
      (cut 32 (m.drop (34 + 32 * p.set.idxOf j.val))))) (fun j => g (.inl (.inr (.inl (.inl (.padCommit id j (blockIn m) (sd j))))))) fun j hj => by
        rw [ia, cs j hj]; exact Yields.look _
    rw [sh.opens, show u4 = bd.cms from sb.2.2.2.1] at res
    rw [show u4 = bd.cms from sb.2.2.2.1]
    simp only [Honest.need_true h0, Honest.lift_bind, made] at ref
    revert res
    rcases eo : p.opens _ bd.cms with u | _ <;> rw [eo] at ref <;> intro res
    · cases ref; exact res
    · rw [show openSums O.H Γ _ _ _ _ _ = _ from oe] at ref
      simp only [Honest.lift_bind, orElse, Option.elim_some] at ref
      rcases Honest.err_bind.1 ref with v | ⟨_, -, v⟩
      · exact (Honest.scoreFold_err v).1 ▸ res
      · exact (Honest.err_pure.1 v).elim
  refine ⟨nofun, ?_⟩
  have len : m.length = 34 + 32 * p.set.length := not_not.1 fun len => by
    unfold Pool.score at run; rw [parse.1 len] at run; cases run
  obtain ⟨sd, e1, cs⟩ := typed len
  unfold Pool.score at run
  simp only [e1, Honest.lift_bind, History.run_bind, History.run_except', Option.some.injEq] at run
  obtain ⟨_, en, run⟩ := run
  obtain ⟨e3, hb⟩ := History.need_ok.1 en
  revert sb run
  rw [watched]
  rcases a.state[blockIn m]! with _ | _ | ⟨d, u⟩ | _ | _ <;> rcases hs : p.state[blockIn m]! with _ | _ | ⟨drawn, bd⟩ | _ | _ <;> intro sb run <;>
    first | exact sb.elim | exact (History.run_throw run).elim | skip
  simp only [History.run_bind, History.run_except', Option.some.injEq, History.run_pure, History.orElse_ok, History.need_ok] at run
  obtain ⟨_, h0, _, -, cells, h5, ⟨scores, j⟩, h6, w⟩ := run
  cases w
  obtain ⟨w₀, hw₀⟩ := held hb hs h0
  obtain ⟨w, hw⟩ : ∃ w, anyOf (padded (G := Y.G) · = u.sums) = some w := by
    rw [anyOf, dif_pos ⟨w₀, by rw [sb.2.2.1, hw₀]⟩]; exact ⟨_, rfl⟩
  have oe := opened_eq (i := i) (S := S) X (dealt i) f (dealt i).1 (id := id) (small hb) w sd
  rw [← z.named.1, ← z.named.2.1, anyOf_some hw, sb.2.2.1, ← e3] at oe
  cases h5.symm.trans oe
  let W (n : Fin Y.ρ.K) : Pad 10 := w n - ∑ l ∈ S, if l ∈ S then g (.inl (.inr (.inl (.inl (.cellPad id l (blockIn m) (sd l) n))))) else 0
  refine ⟨_, Yields.next (fun n => picked g pub.1 u.mu (W n)) (Yields.each _ fun n => ?_) (Yields.pure _), .some (sh.put _ (x := .bound [] _) ?_)⟩
  · refine Yields.next _ (Yields.members (fun l => g (.inl (.inr (.inl (.inl (.cellPad id l (blockIn m) (sd l) n)))))) fun l hl => ?_) ?_
    · rw [ia, cs l hl]; exact Yields.look _
    · simp only [hw, Option.getD_some]
      exact yields_steer pub.1 u.mu (W n)
  refine ⟨sb.1, sb.2.1, sb.2.2.1, sb.2.2.2.1, ?_, ?_⟩
  · have mu : u.mu = bd.mu := sb.2.1
    simp only [List.map_ofFn, mu]
    refine congrArg List.ofFn (funext fun n => ?_)
    simp only [Function.comp, Option.map_map]
    rw [show O.steer bd.mu _ _ = (K.X g 0).steer (dealt i).1 bd.mu _ from rfl, X.steers, (h.keys i).1]
    rfl
  · show ((Parse.elements Y.ρ.K).all (putF scores)).toOption.getD [] = scores
    rw [Honest.all_elements (n := Y.ρ.K) (History.scoreFold_each h6).1]; rfl

end Refine.Glaze.Play
