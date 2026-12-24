import Refine.GlazeNamed.Statement.Recoded
import Refine.GlazeNamed.Proof.Watched.Base
import Refine.GlazeNamed.Proof.Carried.Prove
import Refine.GlazeNamed.Proof.Carried.Answer
import Refine.GlazeNamed.Argument.Proof.Exact.Verdict
import Refine.GlazeNamed.Witness.Carried.Forms
import Glaze.Centred.Game.Proof.Tame
import Glaze.Centred.Game.Figures.Main
/-! # The steps with proofs in the crate's bytes -/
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
open Answer Argument
variable {Y : Setup} {g : Y.Tables} {X : Outer} {φ : Form} {V : Input → Bytes → Option Bool} {dl : Public × Ledger Y.G × Vault Y.G}
  {i : Party Y.ρ} {S : Finset (Party Y.ρ)} {f : Flow} {B : Order Y.G}

theorem brief_leaves {α : Type} {P : α → Prop} {p : Code₃ Y.G α} {n} (h : Brief P p n) (T : (z : Ora₃ Y.G) → z.Ans) :
    ∃ v, fixed T p = .pure v ∧ P v := by
  induction p generalizing n with
  | ret a => exact ⟨a, rfl, h⟩
  | draw => exact h.elim
  | ask z k ih => exact ih _ (h.2 _)
theorem rising_paths (n : ℕ) : ∀ k (s : List (ℕ × Bytes) × List Bytes), s.1.length ≤ n →
    Brief (fun o => ∀ r ∈ o, ∀ p, (r.2 p).length = k) (rising (Γ := Y.G) k s) (k * n)
  | 0, _, _ => by rintro _ ⟨⟩ _; rfl
  | k + 1, s, h => by
    refine ((brief_climbing s.1 s.2).bind (m := k * n) fun o ho => ?_).mono (by rw [Nat.succ_mul]; omega) fun _ x => x
    cases o with
    | none => exact nofun
    | some u =>
      refine (rising_paths n k u ((ho u rfl).trans h)).map fun o w r hr p => ?_
      obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.1 hr
      rw [List.length_append, w v hv, List.length_singleton]
/-- A rebuilt proof has a nonce of 64 bits and paths of 13 nodes. -/
theorem rebuilt_shape (b : Name Y.G) (s d x B) :
    Brief (fun o => ∀ π ∈ o, π.nonce < 2 ^ 64 ∧ ∀ p, ∀ y ∈ π.shown p, y.2.2.length = 13) (rebuilt b s d x B) 381 := by
  unfold rebuilt
  cases em : decode level192 B with
  | none => exact nofun
  | some m =>
    rw [Option.elim_some]
    dsimp only
    refine Brief.mono (n := 1 + (1 + (1 + (27 + (13 * 27 + 0))))) ?_ (by norm_num) fun _ x => x
    refine (Brief.ora _).bind fun γ _ => (Brief.ora _).bind fun e _ => (Brief.ora _).bind fun w _ => ?_
    generalize List.filter _ (List.finRange 8192) = places
    refine Brief.ite nofun (Brief.bind (P := fun _ => True) (Brief.each fun _ => Brief.ora _) fun _ _ => ?_)
    refine Brief.bind (rising_paths 27 13 _ List.length_ofFn.le) fun r hr π hπ => ?_
    obtain ⟨u, hu, w⟩ := Option.bind_eq_some_iff.1 hπ
    split at w <;> cases w
    refine ⟨decode_nonce em, fun p y hy => ?_⟩
    dsimp only at hy
    split at hy <;> cases hy
    rw [List.length_map, hr u hu]
/-- A reply is a head of fixed length and a proof, and the head reads alike before another proof. -/
theorem read_split {Γ : Setting} (hs : Γ.salt = 24) {d raw r} (h : (Pool.readProved Γ d).all raw = .ok r) : r.values.length = 1035 ∧
    r.block.length = 64 ∧ ∃ head : Bytes, head.length = 6394 + 128 * d ∧ raw = head ++ le 4 r.proof.length ++ r.proof ∧
      ∀ π : Bytes, π.length < 2 ^ 32 → (Pool.readProved Γ d).all (head ++ le 4 π.length ++ π) = .ok { r with proof := π } := by
  rw [Parse.all_ok, Pool.readProved] at h
  simp only [Parse.bind_some, Parse.pure_some, hs] at h
  obtain ⟨a, _, a1, es, _, a2, vs, _, a3, sa, _, a4, pa, _, a5, bl, _, a6, bp, _, a7, π, _, a8, rfl, rfl⟩ := h
  have pf (x : List F) : (putF x).length = 6 * x.length := Reader.putF_len x
  refine ⟨Parse.elements_shape a3, (Parse.take_le a6).1, a ++ putF es ++ putF vs ++ sa ++ pa.flatten ++ bl ++ bp.flatten, ?_, ?_, fun π' l => ?_⟩
  · simp only [List.length_append, pf, (Parse.take_le a1).1, Parse.elements_shape a2, Parse.elements_shape a3, (Parse.take_le a4).1,
      Honest.flatten_length _ (Parse.many_shape a5).2.1, (Parse.many_shape a5).1, (Parse.take_le a6).1,
      Honest.flatten_length _ (Parse.many_shape a7).2.1, (Parse.many_shape a7).1]
    omega
  · rw [Parse.take_eq a1, Parse.elements_eq a2, Parse.elements_eq a3, Parse.take_eq a4, Parse.many_eq a5, Parse.take_eq a6, Parse.many_eq a7,
      Parse.string_eq a8]
    simp
  · rw [Parse.all_ok]
    simp only [List.append_assoc, Pool.readProved, hs, Parse.bind_some, Parse.pure_some]
    exact ⟨_, _, Honest.take_app (Parse.take_le a1).1, _, _, Honest.elements_app (Parse.elements_shape a2), _, _,
      Honest.elements_app (Parse.elements_shape a3), _, _, Honest.take_app (Parse.take_le a4).1, _, _,
      Honest.many_app (Parse.many_shape a5).1 (Parse.many_shape a5).2.1, _, _, Honest.take_app (Parse.take_le a6).1, _, _,
      Honest.many_app (Parse.many_shape a7).1 (Parse.many_shape a7).2.1, π', [], by simpa using Honest.string_app (s := []) l, rfl, rfl⟩

theorem step_recode (σ : Signer) {x : Request} (h1 : ¬ (x matches .prove _)) (h2 : ¬ (x matches .answer _)) (seed) :
    σ.step (programsFor (X.recode φ V) dl i S B f) (Y.numbers (X.recode φ V) dl.1 B) (keyFor (X.recode φ V) dl i S B) (x.call seed) =
      σ.step (programsFor X dl i S B f) (Y.numbers X dl.1 B) (keyFor X dl i S B) (x.call seed) := by
  cases x <;> first | exact (h1 rfl).elim | exact (h2 rfl).elim | rfl
/-- Prove gives the same head and link, and the proof in the other form. -/
theorem open_both (p : Pool) (κ) (Γ : Setting) (b k rho bd sent seed) :
    (p.openLeaf (programsFor (X.recode φ V) dl i S B f) Γ κ b k rho bd sent seed).run =
      (p.openLeaf (programsFor X dl i S B f) Γ κ b k rho bd sent seed).run ∧
      (∀ x, (p.openLeaf (programsFor X dl i S B f) Γ κ b k rho bd sent seed).run ≠ some (.ok x)) ∨
    ∃ t values π hd, (bd.content.length = 64 → hd.length = 64) ∧ X.leaf (context p.id κ.id b) p.seeds[b]! (κ.before p.fixed[b * Γ.perBlock + k]! p.coins[b * Γ.perBlock + k]!) = some (some values) ∧
      let l := p.coins[b * Γ.perBlock + k]!.link t
      let head := Pool.view hd k bd.scores[k]! ++ putF (List.ofFn l) ++ putF values ++ p.salts[b * Γ.perBlock + k]! ++
        (path p.tree (p.blocks + (b * Γ.perBlock + k))).flatten ++ p.digests[b]! ++ (path p.tree b).flatten
      (p.openLeaf (programsFor X dl i S B f) Γ κ b k rho bd sent seed).run = some (.ok (head ++ le 4 π.length ++ π, l)) ∧
      (p.openLeaf (programsFor (X.recode φ V) dl i S B f) Γ κ b k rho bd sent seed).run =
        some (.ok (head ++ le 4 (φ.toCrate π).length ++ φ.toCrate π, l)) := by
  unfold Pool.openLeaf
  cases bd.picks[k]! with
  | none => exact .inl ⟨rfl, nofun⟩
  | some pick =>
  by_cases c : sent[p.place]! = bd.scores[k]! ∧ InWindow Γ sent
  swap; · simp only [need, if_neg c]; exact .inl ⟨rfl, nofun⟩
  simp only [need, if_pos c]
  cases p.toss with
  | none => exact .inl ⟨rfl, nofun⟩
  | some t =>
  simp only [orElse, Option.elim_some, ok_bind, show (programsFor (X.recode φ V) dl i S B f).leaf = X.leaf from rfl, show (programsFor X dl i S B f).leaf = X.leaf from rfl,
    show ∀ a b c d e u v w x y z, p.statement (programsFor (X.recode φ V) dl i S B f) a b c d e u v w x y z =
      p.statement (programsFor X dl i S B f) a b c d e u v w x y z from fun _ _ _ _ _ _ _ _ _ _ _ => rfl,
    show (programsFor (X.recode φ V) dl i S B f).prove = fun st x r s s' => (X.prove st x r s s').map (·.map φ.toCrate) from rfl,
    show (programsFor X dl i S B f).prove = X.prove from rfl]
  rcases X.leaf _ _ _ with _ | _ | values
  · exact .inl ⟨rfl, nofun⟩
  · exact .inl ⟨rfl, nofun⟩
  have cb {α β : Type} (a : α) (e) (u : α → Run β) : (Run.call (some (some a)) e >>= u) = u a := rfl
  simp only [cb]
  rcases p.statement _ _ _ _ _ _ _ _ _ _ _ _ with _ | st
  · exact .inl ⟨rfl, nofun⟩
  simp only [some_bind]
  rcases X.prove _ _ _ _ _ with _ | _ | π
  · exact .inl ⟨rfl, nofun⟩
  · exact .inl ⟨rfl, nofun⟩
  · refine .inr ⟨t.lambda, values, π, Pool.head (programsFor X dl i S B f) Γ bd.content pick, fun e => ?_, rfl, rfl, rfl⟩
    unfold Pool.head
    split
    exacts [e, Honest.digest_length ..]

theorem twist_small (hg : Y.Drawn g) (seed j n) (a b) : |(twistAt g seed j n).rounded a b| < 2 ^ 15 := by
  have := Glaze.Game.nearHaarTame _ Glaze.Game.specNearHaar _ (hg (.inl (.inl (.inr (.inl (.inr (.tossOut seed j n))))))) (Pi.single b 1)
  simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, ite_pow, one_pow, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at this
  have le := (Finset.single_le_sum (f := fun i => (twistAt g seed j n).rounded i b ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ a)).trans this
  exact abs_lt_of_sq_lt_sq (le.trans_lt (by norm_num)) (by norm_num)

/-- The check of a reply in the crate's bytes is the check of the rewritten reply. -/
theorem reply_both (hg : Y.Drawn g) (hX : ReadsAll X g φ (idle B)) (hV : Vets g (idle B) V) {p a : Pool} {t t' : Toss} {id : B32} {b l : ℕ}
    {seed : Dig} {lam c} {j : Party Y.ρ} {v : Dig × ℕ × Score} (kK : v.2.1 < B.K) (hid : p.id = str id) (hb : b < p.blocks) (big : p.blocks * B.K < 2 ^ 16)
    (hl : p.set[l]! = j.val) (hs : t.seed = str seed) (hlam : t.lambda = four lam) (sh : Shadows a p) (st : SameToss t' t) (raw : Bytes)
    (short : raw.length < 2 ^ 32) {pick : Pick} (hc : pick.c = chal c) :
    ∃ raw', Yields g (rewritten φ (idle B) a t' b v.2.1 (str v.1) (chal c) (field v.2.2) raw j) raw' ∧ raw'.length < 2 ^ 32 ∧
      (p.checkReply (programsFor (X.recode φ V) dl i S (idle B) f) (Y.numbers X dl.1 (idle B)) t b v.2.1 (str v.1) pick l (field v.2.2) raw).run =
      (p.checkReply (programsFor X dl i S (idle B) f) (Y.numbers X dl.1 (idle B)) t b v.2.1 (str v.1) pick l (field v.2.2) raw').run := by
  obtain ⟨hv, h2, h1⟩ : ∃ hv, Pool.head (programsFor X dl i S (idle B) f) (Y.numbers X dl.1 (idle B)) (str v.1) pick = hv ∧
    Pool.head (programsFor (X.recode φ V) dl i S (idle B) f) (Y.numbers X dl.1 (idle B)) (str v.1) pick = hv := ⟨_, rfl, rfl⟩
  have lt : b * B.K + v.2.1 < p.blocks * B.K := by nlinarith
  have bB : p.blocks ≤ p.blocks * B.K := Nat.le_mul_of_pos_right _ (by omega)
  have div : (b * B.K + v.2.1) / B.K = b := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt kK, Nat.zero_add]
  have dep : Glaze.depth (p.blocks + p.blocks * (Y.numbers X dl.1 (idle B)).perBlock) = Glaze.Game.depth ⟨p.blocks, B.K⟩ := rfl
  have rp (d) : Pool.readProved (Y.sizes (idle B)) d = Pool.readProved (Y.numbers X dl.1 (idle B)) d := rfl
  have cut72 {O : Outside} (hd : Pool.head O (Y.numbers X dl.1 (idle B)) (str v.1) pick = hv) {x : Bytes} : (p.checkReply O (Y.numbers X dl.1 (idle B)) t b v.2.1 (str v.1) pick l (field v.2.2) (x.take 72)).run =
      some (.error (if 72 ≤ x.length ∧ x.take 72 = Pool.view hv v.2.1 (field v.2.2) then .party p.set[l]! else .nobody)) := by
    have bad : ∃ e, (Pool.readProved (Y.numbers X dl.1 (idle B)) (Glaze.Game.depth ⟨p.blocks, B.K⟩)).all (x.take 72) = .error e := by
      rcases e : (Pool.readProved (Y.numbers X dl.1 (idle B)) (Glaze.Game.depth ⟨p.blocks, B.K⟩)).all (x.take 72) with _ | r
      · exact ⟨_, rfl⟩
      rw [Parse.all_ok, Pool.readProved] at e
      obtain ⟨_, _, a1, e⟩ := Parse.bind_some.1 e
      obtain ⟨_, _, a2, -⟩ := Parse.bind_some.1 e
      have := congrArg List.length (Parse.elements_eq a2)
      rw [← (Parse.take_some.1 a1).2.2, List.length_append, List.length_drop, List.length_take] at this
      have l4 := Parse.elements_shape a2
      simp only [putF, List.length_flatMap, le_length, List.map_const', List.sum_replicate, smul_eq_mul, l4] at this
      omega
    obtain ⟨e, bad⟩ := bad
    simp only [Pool.checkReply, hd, dep, bad, List.take_take, Nat.min_self, List.length_take, need]
    by_cases w : 72 ≤ x.length ∧ x.take 72 = Pool.view hv v.2.1 (field v.2.2)
    · rw [if_pos ⟨by omega, w.2⟩, if_pos w]; rfl
    · rw [if_neg fun u => w ⟨by omega, u.2⟩, if_neg w]; rfl
  have small : (raw.take 72).length < 2 ^ 32 := by rw [List.length_take]; omega
  rw [rewritten, partsOf, sh.named.2.2.2, rp]
  rcases er : (Pool.readProved (Y.numbers X dl.1 (idle B)) (Glaze.Game.depth ⟨p.blocks, B.K⟩)).all raw with e | r
  · refine ⟨_, Yields.pure _, small, ?_⟩
    rw [cut72 h2]
    simp only [Pool.checkReply, h1, dep, er, need]
    split <;> rfl
  obtain ⟨lv, lb, head, lh, eh, again⟩ := read_split rfl er
  obtain ⟨links, values, salt, pa, block, bp, π₀⟩ := r
  dsimp only at lv lb eh again
  obtain ⟨x, rfl⟩ := exists_leaf values lv
  obtain ⟨d, rfl⟩ := exists_str lb
  obtain ⟨ℓ, rfl⟩ := exists_four links
  have d17 : Glaze.Game.depth ⟨p.blocks, B.K⟩ ≤ 17 := Nat.clog_le_of_le_pow (show p.blocks + p.blocks * B.K ≤ 2 ^ 17 by omega)
  let s : FullClaim Y.G := ⟨b * B.K + v.2.1, v.1, c, twistAt g seed j (b * B.K + v.2.1), lam, v.2.2, ℓ, B.row⟩
  obtain ⟨o, eo, ho⟩ := brief_leaves (rebuilt_shape (id, j, b) s.shown (narrow d) x π₀) (argued g)
  have wp (π : Bytes) : withProof raw ⟨four ℓ, leafList x, salt, pa, str d, bp, π₀⟩ π = head ++ le 4 π.length ++ π := by
    rw [withProof, eh, List.append_assoc head, List.take_left' (by simp only [List.length_append, le_length]; omega)]
  have h72 (π : Bytes) : (head ++ le 4 π.length ++ π).take 72 = head.take 72 ∧ 72 ≤ (head ++ le 4 π.length ++ π).length := by
    rw [List.append_assoc, List.take_append_of_le_length (by omega), List.length_append]; exact ⟨rfl, by omega⟩
  have lo (π) (e : o = some π) : (φ.enc π).length < 2 ^ 30 := φ.short π (ho π e).1 (ho π e).2
  refine ⟨o.elim (raw.take 72) fun π => head ++ le 4 (φ.enc π).length ++ φ.enc π, ?_, ?_, ?_⟩
  · rw [Except.toOption, Option.elim_some, st.1, hs, cut_str, st.2, hlam, sh.named.1, hid, cut_str, cut_str]
    refine Yields.next _ (Yields.look _) (Yields.next o (Yields.argued (rebuilt_shape ..).cheap.1 ?_) (Yields.of_eq (by simp only [wp])))
    obtain ⟨x', e1, e2⟩ : ∃ x', (anyOf (leafList · = leafList x)).getD 0 = x' ∧ leafList x' = leafList x := by
      rcases e : anyOf (leafList · = leafList x) with _ | x'
      exacts [(anyOf_none e x rfl).elim, ⟨x', rfl, anyOf_some (P := (leafList · = leafList x)) e⟩]
    rw [e1, Reader.leafList_same e2, show (fun e : Fin 256 => (chal c).toList[e.val]!) = c from funext fun e => by simp [chal],
      show (fun e => field.symm (four lam e)) = lam from funext fun e => by simp [four],
      show (fun e => field.symm (four ℓ e)) = ℓ from funext fun e => by simp [four], RingEquiv.symm_apply_apply,
      show cut 48 (str d) = narrow d from funext fun e => by
        rw [cut, getElem!_pos _ _ (by rw [str_length]; omega)]; exact List.getElem_ofFn ..]
    exact eo
  · cases o with
    | none => exact small
    | some π => have := lo π rfl; simp only [Option.elim_some, List.length_append, le_length]; omega
  have r72 := h72 π₀
  rw [← eh] at r72
  by_cases w : 72 ≤ raw.length ∧ raw.take 72 = Pool.view hv v.2.1 (field v.2.2)
  swap
  · have no {O : Outside} (hd : Pool.head O (Y.numbers X dl.1 (idle B)) (str v.1) pick = hv) {y : Bytes} (e : y.take 72 = raw.take 72) :
        (p.checkReply O (Y.numbers X dl.1 (idle B)) t b v.2.1 (str v.1) pick l (field v.2.2) y).run = some (.error .nobody) := by
      simp only [Pool.checkReply, hd]; rw [need, if_neg fun u => w ⟨r72.2, e ▸ u.2⟩]; rfl
    rw [no h1 rfl, no h2]
    cases o with
    | none => simp only [Option.elim_none, List.take_take, Nat.min_self]
    | some π => exact (h72 _).1.trans r72.1.symm
  obtain ⟨sf, rot, e1, -, e2⟩ := hX.gives (.inl (.inr (.inl (.inr (.tossOut seed j (b * B.K + v.2.1)))))) (by omega)
  have stm : p.statement (programsFor X dl i S (idle B) f) (Y.numbers X dl.1 (idle B)) t p.set[l]! b v.2.1 (chal c) (str v.1) (field v.2.2)
      (four ℓ) (str d) (leafList x) = some (statement (Y.numbers X dl.1 (idle B)) (G := Y.G) (id, j, 0) s (str d) (leafList x)) := by
    have s' : shifts (programsFor X dl i S (idle B) f).H = shifts X.H := by funext a b c; rw [shifts, shifts, stream, own_H (by decide)]; rfl
    have : (programsFor X dl i S (idle B) f).expand (str seed) j (b * B.K + v.2.1) = some rot := e1
    simp only [s, Pool.statement, hl, hs, show (Y.numbers X dl.1 (idle B)).perBlock = B.K from rfl, this, s', ← sf, hlam, hid, statement, div,
      Late.chal_list, Option.bind_eq_bind, Option.bind_some]
    rw [show (programsFor X dl i S (idle B) f).rounded rot = some _ from congrArg some e2]
    rfl
  rw [← hc] at stm
  have vt := hV X dl.1 (id, j, 0) s d x π₀
  have dv : s.n / B.K = b := div
  dsimp only at vt
  rw [dv, eo] at vt
  rw [check_of (O := programsFor (X.recode φ V) dl i S (idle B) f) (Γ := Y.numbers X dl.1 (idle B)) (p := p) (t := t) (b := b) (c := pick) (l := l)
    (r := ⟨four ℓ, leafList x, salt, pa, str d, bp, π₀⟩) (by rw [h1]; exact w) (dep ▸ er) stm (vt (by omega) (by show b * B.K + _ < _; omega) rfl (twist_small hg _ _ _))]
  cases o with
  | none =>
    rw [Option.elim_none, cut72 h2, if_pos w, if_neg fun u => ?_]
    obtain ⟨π, e, -⟩ := of_decide_eq_true u.2.2
    cases Argument.pure_same e
  | some π =>
    have vf := hX.verifies dl.1 (id, j, 0) s d x (φ.enc π) (by show s.n / B.K < _; rw [dv]; omega) rfl
    rw [dv, φ.back] at vf
    rw [Option.elim_some, check_of (O := programsFor X dl i S (idle B) f) (Γ := Y.numbers X dl.1 (idle B)) (p := p) (t := t) (b := b) (c := pick) (l := l)
      (r := ⟨four ℓ, leafList x, salt, pa, str d, bp, φ.enc π⟩) (by rw [h2]; exact ⟨(h72 _).2, ((h72 _).1.trans r72.1.symm).trans w.2⟩)
      (dep ▸ again _ ((lo π rfl).trans (by norm_num))) stm vf]
    refine congrArg some (if_congr (and_congr_right' (and_congr_right' ?_)) rfl rfl)
    simp only [decide_eq_true_eq]
    exact ⟨fun ⟨_, e, u⟩ => ⟨π, rfl, by cases Argument.pure_same e; exact u⟩, fun ⟨_, e, u⟩ => ⟨π, rfl, by cases e; exact u⟩⟩

end Refine.Glaze.Play
