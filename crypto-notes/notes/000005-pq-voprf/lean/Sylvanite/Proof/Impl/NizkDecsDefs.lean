import Sylvanite.Proof.Impl.NizkWf
import Sylvanite.Proof.Impl.Merkle
import Sylvanite.Proof.Impl.Challenge
import Sylvanite.Proof.Math.Nizk.WireOracle
/-! The oracle calls of the proof system, and the prover and verifier on words, unrolled. -/
open Aeneas Aeneas.Std sylvanite_core
variable {𝒪 : List Sylvanite.Byte → Sylvanite.Block} [Sylvanite.Hashing 𝒪]

namespace Sylvanite.Impl
open Nizk Hash

/-- The challenge of round `i`. -/
def rawChal (dom B i : ℕ) (h : Digest) : Raw B := fun s j =>
  hashFn (streamIn (tag (dom + 5) i) h (BitVec.ofNat 64 s) (BitVec.ofNat 64 j))

/-- The query stream of a nonce. -/
def rawQuery (dom B : ℕ) (h : Digest) (n : ℕ) : Raw B := fun _ j =>
  hashFn (streamIn (tag (dom + 6) 0) h (BitVec.ofNat 64 n) (BitVec.ofNat 64 j))

def hRoot (dom : ℕ) (h rt : Digest) : Digest := fs hashFn (tag (dom + 1) 0) h (List.ofFn rt)
def hAbs (dom i : ℕ) (h : Digest) (ws : List Word) : Digest := fs hashFn (tag (dom + 4) i) h ws
def hLeaf (dom i : ℕ) (ws : List Word) : Digest := hash hashFn (tag (dom + 2) i) ws
def hNode (dom : ℕ) : ℕ → Digest → Digest → Digest := node hashFn (tag (dom + 3) 0)

/-- The first `digestWords` words. -/
def rootOf (ws : List Word) : Digest := fun i => ws.getD i 0

/-- Positions come with a passed grinding test, and are `l` values below `2 ^ logN`. -/
theorem Raw.pos_some {B g logN l : ℕ} {x : Raw B} {S} (h : x.pos g logN l = some S) :
    x.grind g = true ∧ S.length = l ∧ ∀ i ∈ S, i < 2 ^ logN := by
  have tr : ∀ {α : Type} (f : Word → Option α) t s a, ((Sampler.tries f t).run s).1 = some a → ∃ w, f w = some a := by
    intro α f t
    induction t with
    | zero => intro s a h; simp [Sampler.tries, Sampler.run] at h
    | succ t ih =>
      intro s a h
      simp only [Sampler.tries, Sampler.run] at h
      split at h
      · rename_i b hb; simp only [Sampler.run, Option.some.injEq] at h; exact ⟨_, h ▸ hb⟩
      · exact ih _ _ h
  have key : ∀ l v s S, ((Sampler.positionsFrom logN l v).run s).1 = some S → (∀ i ∈ v, i < 2 ^ logN) →
      S.length = v.length + l ∧ ∀ i ∈ S, i < 2 ^ logN := by
    intro l
    induction l with
    | zero => intro v s S h hv; simp only [Sampler.positionsFrom, Sampler.run, Option.some.injEq] at h; subst h; exact ⟨rfl, hv⟩
    | succ l ih =>
      intro v s S h hv
      rw [Sampler.positionsFrom, Challenge.run_bind'] at h
      cases e : ((Sampler.fresh logN v).run s).1 with
      | none => rw [e] at h; simp [Sampler.run] at h
      | some c =>
        rw [e] at h
        obtain ⟨w, hw⟩ := tr _ _ _ _ e
        have hc : c < 2 ^ logN := by
          split at hw
          · cases hw
          · cases hw; exact Nat.mod_lt _ (by positivity)
        obtain ⟨h1, h2⟩ := ih _ _ _ h (by
          intro i hi; rcases (List.mem_orderedInsert _).1 hi with rfl | hi; exacts [hc, hv i hi])
        exact ⟨by rw [h1, List.orderedInsert_length]; omega, h2⟩
  unfold Raw.pos Sampler.queries at h
  simp only [Sampler.run] at h
  split at h
  · rename_i hg
    simpa [Raw.grind, hg] using key l [] _ S h (by simp)
  · simp [Sampler.run] at h

section
variable {St Wit Coins Msg Leaf Part : Type} {B : ℕ}

theorem oracle_chal (w : Wire St Msg Leaf) {i} (h) (hi : i < 2 ^ 32) (hB : B ≤ 2 ^ 64) :
    (w.oracle B hashFn).xof (.chal i h) = rawChal w.dom B i h := by
  funext s j
  have : j.val < 2 ^ 64 := lt_of_lt_of_le j.2 hB
  simp only [Wire.oracle, Wire.enc, Wire.str, Wire.xofStr, hi, this, and_self, if_true, Option.getD_some, rawChal]
theorem chalX_eq {dom i} (h) (hi : i < 2 ^ 32) (hB : B ≤ 2 ^ 64) : chalX B dom i h = rawChal dom B i h :=
  oracle_chal _ h hi hB
theorem oracle_query_stream (w : Wire St Msg Leaf) (h) {n} (hi : n < 2 ^ 32) (hB : B ≤ 2 ^ 64) :
    Raw.stream ((w.oracle B hashFn).xof (.query h n)) 0 = (rawQuery w.dom B h n).stream 0 := by
  unfold Raw.stream
  congr 2
  funext j
  have : j.val < 2 ^ 64 := lt_of_lt_of_le j.2 hB
  simp only [Wire.oracle, Wire.enc, Wire.str, Wire.xofStr, hi, this, and_self, if_true, Option.getD_some, rawQuery]
theorem oracle_query_pos (w : Wire St Msg Leaf) (h) {n} (hi : n < 2 ^ 32) (hB : B ≤ 2 ^ 64) (g N l) :
    Raw.pos g N l ((w.oracle B hashFn).xof (.query h n)) = (rawQuery w.dom B h n).pos g N l := by
  unfold Raw.pos; rw [oracle_query_stream w h hi hB]
theorem oracle_query_grind (w : Wire St Msg Leaf) (h) {n} (hi : n < 2 ^ 32) (hB : B ≤ 2 ^ 64) (g) :
    Raw.grind g ((w.oracle B hashFn).xof (.query h n)) = (rawQuery w.dom B h n).grind g := by
  unfold Raw.grind; rw [oracle_query_stream w h hi hB]
theorem oracle_root (w : Wire St Msg Leaf) (h r) :
    (w.oracle B hashFn).hash (.root h r) = hRoot w.dom h r := rfl
theorem oracle_absorb (w : Wire St Msg Leaf) {i m ws} (h) (hi : i < 2 ^ 32) (hm : w.msg i m = some ws) :
    (w.oracle B hashFn).hash (.absorb i h m) = hAbs w.dom i h ws := w.oracle_absorb B _ hi h hm
theorem oracle_leaf (w : Wire St Msg Leaf) {i} (v) (hi : i < 2 ^ 32) :
    (w.oracle B hashFn).hash (.leaf i v) = hLeaf w.dom i (w.leaf v) := w.oracle_leaf B _ hi v
theorem oracle_node (w : Wire St Msg Leaf) {i} (a b) (hi : i < 2 ^ 32) :
    (w.oracle B hashFn).hash (.node i a b) = hNode w.dom i a b := w.oracle_node B _ hi a b

/-- The prover's tree over the leaves `leaf`. -/
noncomputable def treeOf (w : Wire St Msg Leaf) (B logN : ℕ) (leaf : ℕ → Leaf) : ℕ → Digest :=
  Merkle.build (m := Id) (fun i a b => (w.oracle B hashFn).hash (.node i a b)) logN fun x =>
    ((List.range (2 ^ logN)).map fun x =>
      ((w.oracle B hashFn).hash (.leaf (2 ^ logN + x) (leaf x)) : Digest)).getD x default

/-- The words after the last message: nonce, columns, siblings. -/
noncomputable def closeOf (c : Codec St Msg Leaf Part) (P : Iop St Wit Coins Msg Part Leaf (Raw B)) (h : Digest)
    (leaf : ℕ → Leaf) (t : ℕ → Digest) : Option (List Word) :=
  Option.bind (P.findNonce (m := Id) (c.oracle B hashFn) h P.maxNonce 0) fun nx =>
    (P.pos nx.2).map fun S => BitVec.ofNat 64 nx.1 ::
      (c.encParts (S.map fun i => P.part (leaf i)) ++ (Merkle.siblings P.logN t S).flatMap List.ofFn)

variable (c : Codec St Msg Leaf Part) (P : Iop St Wit Coins Msg Part Leaf (Raw B))

theorem mapM_id {α β : Type} (f : α → Id β) (l : List α) : l.mapM (m := Id) f = l.map f := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.mapM_cons, ih]; rfl

theorem prove_eq (st : St) (w : Wit) (coins : Coins) :
    c.prove P hashFn st w coins =
      Option.bind (P.rounds (m := Id) (c.oracle B hashFn) st w coins P.n
        (hRoot c.dom ((c.oracle B hashFn).hash (.init st))
          (treeOf c.toWire B P.logN (P.leaf st w coins) 1)) [] []) fun r =>
      (closeOf c P r.1 (P.leaf st w coins) (treeOf c.toWire B P.logN (P.leaf st w coins))).map fun tl =>
        List.ofFn (treeOf c.toWire B P.logN (P.leaf st w coins) 1) ++ (c.encMsgs 0 r.2.1 ++ tl) := by
  unfold Codec.prove Iop.prove closeOf treeOf Iop.hashLeaves
  simp only [mapM_id, Bind.bind, Pure.pure, oracle_root]
  split
  · rename_i e; simp only [e]; rfl
  · rename_i e; simp only [e, Option.bind_some]
    split
    · rename_i e; simp only [e]; rfl
    · rename_i e; simp only [e, Option.bind_some]
      split
      · rename_i e; simp only [e]; rfl
      · rename_i e; simp only [e]; rfl

/-- One round of the prover, for the message `mi` on the new challenge `x`. -/
theorem rounds_succ (st w coins r h ms xs) {x mi} (hi : xs.length < 2 ^ 32) (hB : B ≤ 2 ^ 64)
    (hx : x = rawChal c.dom B xs.length h)
    (hm : mi = P.msg st w coins (xs ++ [x])) :
    P.rounds (m := Id) (c.oracle B hashFn) st w coins (r + 1) h ms xs =
      if P.ok st (ms ++ [mi]) (xs ++ [x]) then
        P.rounds (m := Id) (c.oracle B hashFn) st w coins r
          ((c.oracle B hashFn).hash (.absorb xs.length h mi)) (ms ++ [mi]) (xs ++ [x])
      else none := by
  subst hx hm; rw [← oracle_chal c.toWire h hi hB]; rfl

theorem replay_nil (h xs) : Iop.replay (m := Id) (c.oracle B hashFn) h xs [] = (h, xs) := rfl

theorem replay_cons (h xs mi ms) (hi : xs.length < 2 ^ 32) (hB : B ≤ 2 ^ 64) :
    Iop.replay (m := Id) (c.oracle B hashFn) h xs (mi :: ms) =
      Iop.replay (m := Id) (c.oracle B hashFn) ((c.oracle B hashFn).hash (.absorb xs.length h mi))
        (xs ++ [rawChal c.dom B xs.length h]) ms := by
  rw [← oracle_chal c.toWire h hi hB]; rfl

theorem rootLevel_congr {D : Type} {f g : ℕ → D → D → D} {N : ℕ} (h : ∀ i < N, f i = g i) (cur : List (ℕ × D))
    (s : List D) (hc : ∀ x ∈ cur, x.1 < N) :
    Merkle.rootLevel (m := Id) f cur s = Merkle.rootLevel (m := Id) g cur s ∧
      ∀ o : List (ℕ × D) × List D, Merkle.rootLevel (m := Id) g cur s = some o → ∀ x ∈ o.1, x.1 < N := by
  have hp : ∀ i < N, ∀ a c, Merkle.parent (m := Id) f i a c = Merkle.parent (m := Id) g i a c := by
    intro i hi a c; simp only [Merkle.parent, h (i / 2) (by omega)]
  induction cur, s using Merkle.rootLevel.induct with
  | case1 s => exact ⟨rfl, by rintro o ⟨⟩; simp⟩
  | case2 x => simp [Merkle.rootLevel, Pure.pure]
  | case3 x c s =>
    have := hc x (by simp)
    simp only [Merkle.rootLevel, Bind.bind, Pure.pure, hp _ this, true_and]
    rintro o ⟨⟩; simp; omega
  | case4 x y r s hxy ih =>
    have := hc x (by simp)
    obtain ⟨i1, i2⟩ := ih fun z hz => hc z (by simp [hz])
    rw [Merkle.rootLevel.eq_def (m := Id) f, Merkle.rootLevel.eq_def (m := Id) g]
    simp only [if_pos hxy, Bind.bind, Pure.pure, i1, h (x.1 / 2) (by omega), true_and]
    intro o ho z hz
    obtain ⟨o', h1, rfl⟩ := Option.map_eq_some_iff.1 ho
    rcases List.mem_cons.1 hz with rfl | hz
    · show x.1 / 2 < N; omega
    · exact i2 o' h1 z hz
  | case5 x y r hxy => rw [Merkle.rootLevel, Merkle.rootLevel, if_neg hxy, if_neg hxy]; simp [Pure.pure]
  | case6 x y r hxy c s ih =>
    have := hc x (by simp)
    obtain ⟨i1, i2⟩ := ih fun z hz => hc z (List.mem_cons_of_mem _ hz)
    rw [Merkle.rootLevel, Merkle.rootLevel, if_neg hxy, if_neg hxy]
    simp only [Bind.bind, Pure.pure, i1, hp _ this, true_and]
    intro o ho z hz
    obtain ⟨o', h1, rfl⟩ := Option.map_eq_some_iff.1 ho
    rcases List.mem_cons.1 hz with rfl | hz
    · show x.1 / 2 < N; omega
    · exact i2 o' h1 z hz

theorem climb_congr {D : Type} {f g : ℕ → D → D → D} {N : ℕ} (h : ∀ i < N, f i = g i) (k : ℕ)
    (cur : List (ℕ × D)) (s : List D) (hc : ∀ x ∈ cur, x.1 < N) :
    Merkle.climb (m := Id) f k cur s = Merkle.climb (m := Id) g k cur s := by
  induction k generalizing cur s with
  | zero => rfl
  | succ k ih =>
    obtain ⟨h1, h2⟩ := rootLevel_congr h cur s hc
    simp only [Merkle.climb, Bind.bind, h1]
    split
    · rfl
    · rename_i o e; exact ih _ _ (h2 o e)

theorem root_congr {D : Type} {f g : ℕ → D → D → D} {logN : ℕ} (h : ∀ i < 2 * 2 ^ logN, f i = g i)
    (o : List (ℕ × D)) (s : List D) (hc : ∀ x ∈ o, x.1 < 2 ^ logN) :
    Merkle.root (m := Id) f logN o s = Merkle.root (m := Id) g logN o s := by
  simp only [Merkle.root, Bind.bind]
  rw [climb_congr h]
  intro x hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
  have := hc y hy
  show 2 ^ logN + y.1 < _; omega

/-- The verifier on a decoded proof. -/
theorem iop_verify_iff {g l : ℕ} (hN : P.logN ≤ 16) (hB : B ≤ 2 ^ 64) (hg : P.grind = Raw.grind g)
    (hpos : P.pos = Raw.pos g P.logN l) (st : St) (π : Proof Msg Part Digest) (hn : π.nonce < 2 ^ 32) :
    @Eq Bool (P.verify (m := Id) (c.oracle B hashFn) st π) true ↔ ∃ S h xs,
      Iop.replay (m := Id) (c.oracle B hashFn)
        (hRoot c.dom ((c.oracle B hashFn).hash (.init st)) π.rt) [] π.msgs = (h, xs) ∧
      (rawQuery c.dom B h π.nonce).pos g P.logN l = some S ∧
      π.msgs.length = P.n ∧ π.parts.length = S.length ∧
      Merkle.root (m := Id) (hNode c.dom) P.logN ((S.zip π.parts).map fun ip =>
        (ip.1, hLeaf c.dom (2 ^ P.logN + ip.1) (c.leaf (P.derive st π.msgs xs ip.1 ip.2)))) π.sibs = some π.rt ∧
      P.check st π.msgs xs = true := by
  have hp : 2 * 2 ^ P.logN ≤ 2 ^ 32 := by
    have : 2 ^ P.logN ≤ 2 ^ 16 := Nat.pow_le_pow_right (by norm_num) hN
    omega
  unfold Iop.verify
  simp only [mapM_id, Bind.bind, Pure.pure, oracle_root, hg, hpos, oracle_query_pos c.toWire _ hn hB,
    oracle_query_grind c.toWire _ hn hB]
  generalize Iop.replay (m := Id) (c.oracle B hashFn) _ [] π.msgs = hx
  obtain ⟨h, xs⟩ := hx
  dsimp only
  cases e : (rawQuery c.dom B h π.nonce).pos g P.logN l with
  | none =>
    simp only [Bool.false_eq_true, false_iff]
    rintro ⟨S, h', xs', ⟨⟩, e', -⟩
    rw [e] at e'; cases e'
  | some S =>
    obtain ⟨g1, -, g3⟩ := Raw.pos_some e
    have hz : ∀ ip ∈ S.zip π.parts, ip.1 < 2 ^ P.logN := fun ip h => g3 _ (List.of_mem_zip h).1
    have e1 : (S.zip π.parts).map (fun ip => ((ip.1, (c.oracle B hashFn).hash
          (.leaf (2 ^ P.logN + ip.1) (P.derive st π.msgs xs ip.1 ip.2))) : ℕ × Digest)) =
        (S.zip π.parts).map fun ip =>
          (ip.1, hLeaf c.dom (2 ^ P.logN + ip.1) (c.leaf (P.derive st π.msgs xs ip.1 ip.2))) :=
      List.map_congr_left fun ip h => by rw [oracle_leaf c.toWire _ (by have := hz ip h; omega)]
    simp only [e1]
    rw [root_congr (g := hNode c.dom) (fun i hi => by funext a b; exact oracle_node c.toWire a b (by omega))
      _ _ (by intro x hx; obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx; exact hz y hy)]
    simp only [g1, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨⟨a, b⟩, d⟩, f⟩; exact ⟨S, h, xs, rfl, e, a, b, d, f⟩
    · rintro ⟨S', h', xs', ⟨⟩, e', a, b, d, f⟩
      rw [e] at e'; cases e'; exact ⟨⟨⟨a, b⟩, d⟩, f⟩

/-- The verifier on words. -/
theorem verify_iff {g l : ℕ} (hN : P.logN ≤ 16) (hB : B ≤ 2 ^ 64) (hg : P.grind = Raw.grind g)
    (hpos : P.pos = Raw.pos g P.logN l) (st : St) (ws : List Word) :
    c.verify P hashFn st ws = true ↔ num(digestWords) ≤ ws.length ∧ ∃ ms nonce rest parts sw S h xs,
      c.decMsgs 0 c.n (ws.drop num(digestWords)) = some (ms, nonce :: rest) ∧ nonce.toNat < 2 ^ 32 ∧
      c.decParts rest = some (parts, sw) ∧ num(digestWords) ∣ sw.length ∧
      Iop.replay (m := Id) (c.oracle B hashFn)
        (hRoot c.dom ((c.oracle B hashFn).hash (.init st)) (rootOf ws)) [] ms = (h, xs) ∧
      (rawQuery c.dom B h nonce.toNat).pos g P.logN l = some S ∧
      ms.length = P.n ∧ parts.length = S.length ∧
      Merkle.root (m := Id) (hNode c.dom) P.logN ((S.zip parts).map fun ip =>
        (ip.1, hLeaf c.dom (2 ^ P.logN + ip.1) (c.leaf (P.derive st ms xs ip.1 ip.2)))) (digests sw) =
        some (rootOf ws) ∧
      P.check st ms xs = true := by
  unfold Codec.verify
  constructor
  · intro h
    split at h
    · cases h
    · rename_i π e
      unfold Codec.decProof at e
      split at e
      · cases e
      · rename_i h6
        obtain ⟨⟨ms, r⟩, e1, e⟩ := Option.bind_eq_some_iff.1 e
        cases r with
        | nil => cases e
        | cons nonce rest =>
          dsimp only at e
          split at e
          · cases e
          · rename_i hn
            obtain ⟨⟨parts, sw⟩, e2, e⟩ := Option.bind_eq_some_iff.1 e
            split at e
            · rename_i hs
              cases e
              obtain ⟨S, h', xs, a⟩ := (iop_verify_iff c P hN hB hg hpos st _ (by simpa using hn)).1 h
              exact ⟨by omega, ms, nonce, rest, parts, sw, S, h', xs, e1, by omega, e2,
                Nat.dvd_of_mod_eq_zero hs, a⟩
            · cases e
  · rintro ⟨h6, ms, nonce, rest, parts, sw, S, h, xs, e1, hn, e2, hs, a⟩
    have e : c.decProof ws = some ⟨rootOf ws, ms, nonce.toNat, parts, digests sw⟩ := by
      unfold Codec.decProof
      rw [if_neg (by omega), e1, Option.bind_some]
      dsimp only
      rw [if_neg (by omega), e2, Option.bind_some, if_pos (Nat.mod_eq_zero_of_dvd hs)]; rfl
    rw [e]
    exact (iop_verify_iff c P hN hB hg hpos st _ hn).2 ⟨S, h, xs, a⟩

end

/-- `tree` holds the nodes `1, …, 2 · 2 ^ logN - 1` of `t`. -/
def TreeRep (logN : ℕ) (tree : List Merkle.Dg) (t : ℕ → Digest) : Prop :=
  tree.length = 2 * 2 ^ logN ∧ ∀ i, 1 ≤ i → i < 2 * 2 ^ logN → Merkle.treeV tree i = t i

/-- `rows` holds the coefficients of the rows `P` in the order `ix`, then the masks `M`. -/
structure RowsRep {q : ℕ} [Fact q.Prime] {ι : Type} {n η d : ℕ} (ix : ι ≃ Fin n) (rows : List VecU)
    (P : ι → Polynomial (ZMod q)) (M : Polys (ZMod q) η d) : Prop where
  mat : IsMat q (n + η) (d + 1) rows fun i c =>
    if h : i < n then (P (ix.symm ⟨i, h⟩)).coeff c else ext0 (ext0 M (i - n)) c
  deg : ∀ i, (P i).natDegree ≤ d

/-- A matrix on `Fin` indices, extended by zero. -/
def ext2 {α : Type} [Zero α] {a b : ℕ} (M : Fin a → Fin b → α) (i j : ℕ) : α := ext0 (ext0 M i) j

/-- What `read_opened` returns. -/
structure OpenedRep {q : ℕ} {ι : Type} {n η d l no : ℕ} (logN : ℕ) (ix : ι ≃ Fin n) (o : nizk_decs.Opened)
    (S : List ℕ) (cols : Fin l → Fin no → ZMod q) (C : Fin η → Fin (d + 1) → ZMod q)
    (Γ : Fin η → ι → ZMod q) : Prop where
  pos : Merkle.idsV o.pos.val = S
  len : o.pos.val.length = l
  lt : ∀ x ∈ o.pos.val, x.val < 2 ^ logN
  cols : IsMat q l no o.cols.val (ext2 cols)
  cm : IsMat q η (d + 1) o.cm.val (ext2 C)
  gm : IsMat q η n o.gm.val (ext2 fun j i => Γ j (ix.symm i))

end Sylvanite.Impl
