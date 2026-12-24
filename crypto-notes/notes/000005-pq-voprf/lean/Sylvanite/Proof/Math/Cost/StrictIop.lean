import Sylvanite.Spec.Math.Cost.MidInst
import Sylvanite.Proof.Math.Cost.Mid
import Sylvanite.Proof.Math.Cost.Samp
import Sylvanite.Proof.Math.Protocol.Final
import Sylvanite.Proof.Math.Protocol.Bytes.Proofs
/-! The first-entry rule of the extractor, and the verifier in two stages, for any oracle proof. -/
open ENNReal
set_option linter.unusedSectionVars false
namespace Sylvanite.Nizk
open Privacy
variable {St Wit Coins Msg Part Leaf X D : Type} [DecidableEq (Q St Msg Leaf D)] [DecidableEq D]

/-! ### The oldest entries -/
section First
variable {L : NLog St Msg Leaf D X} (hn : L.NodupKeys) (hi : (hashes L).Inj)
include hn hi

theorem firstNode_iff {j d a b} :
    firstNode L j d = some (a, b) ↔ hashes L (.node j a b) = some d := by
  have fw : ∀ {a b}, firstNode L j d = some (a, b) → hashes L (.node j a b) = some d := by
    intro a b h0
    obtain ⟨e, he, h⟩ := List.exists_of_findSome?_eq_some h0
    clear h0
    rcases e with ⟨(_ | _ | _ | _ | _) | _, d'⟩ <;> simp only [reduceCtorEq] at h
    split_ifs at h with c
    obtain ⟨rfl, rfl⟩ := c
    cases h
    exact Log.get_of_mem hn (List.mem_reverse.1 he)
  refine ⟨fw, fun h => ?_⟩
  have : (firstNode L j d).isSome := List.findSome?_isSome_iff.2
    ⟨_, List.mem_reverse.2 (Log.mem_of_get h), by simp⟩
  obtain ⟨⟨a', b'⟩, e⟩ := Option.isSome_iff_exists.1 this
  cases hi _ _ _ h (fw e)
  exact e

theorem firstLeaf_iff {j d v} : firstLeaf L j d = some v ↔ hashes L (.leaf j v) = some d := by
  have fw : ∀ {v}, firstLeaf L j d = some v → hashes L (.leaf j v) = some d := by
    intro v h0
    obtain ⟨e, he, h⟩ := List.exists_of_findSome?_eq_some h0
    clear h0
    rcases e with ⟨(_ | _ | _ | _ | _) | _, d'⟩ <;> simp only [reduceCtorEq] at h
    split_ifs at h with c
    obtain ⟨rfl, rfl⟩ := c
    cases h
    exact Log.get_of_mem hn (List.mem_reverse.1 he)
  refine ⟨fw, fun h => ?_⟩
  have : (firstLeaf L j d).isSome := List.findSome?_isSome_iff.2
    ⟨_, List.mem_reverse.2 (Log.mem_of_get h), by simp⟩
  obtain ⟨v', e⟩ := Option.isSome_iff_exists.1 this
  cases hi _ _ _ h (fw e)
  exact e

theorem digestAt_iff {rt : D} {j d} (hj : 1 ≤ j) :
    digestAt L rt j = some d ↔ Merkle.Path (fun j a b => hashes L (.node j a b)) j d rt := by
  constructor
  · induction j using Nat.strong_induction_on generalizing d with
    | _ j ih =>
      rw [digestAt]
      split_ifs with h
      · rintro ⟨⟩
        obtain rfl : j = 1 := by omega
        exact .top _
      all_goals
        intro e
        simp only [Option.map_eq_some_iff, Option.bind_eq_some_iff] at e
        obtain ⟨⟨a, b⟩, ⟨c, e1, e2⟩, rfl⟩ := e
        have p := ih (j / 2) (by omega) (by omega) e1
        have e2 := (firstNode_iff hn hi).1 e2
      · have := Merkle.Path.left (by omega) e2 p
        rwa [show 2 * (j / 2) = j by omega] at this
      · have := Merkle.Path.right (by omega) e2 p
        rwa [show 2 * (j / 2) + 1 = j by omega] at this
  · intro p
    clear hj
    induction p with
    | top d => rw [digestAt, dif_pos le_rfl]
    | @left i a b c r h1 e _ ih =>
      rw [digestAt, dif_neg (by omega), show 2 * i / 2 = i by omega, ih, Option.bind_some,
        (firstNode_iff hn hi).2 e]
      simp
    | @right i a b c r h1 e _ ih =>
      rw [digestAt, dif_neg (by omega), show (2 * i + 1) / 2 = i by omega, ih, Option.bind_some,
        (firstNode_iff hn hi).2 e]
      simp

theorem committedFirst_eq (logN : ℕ) (rt : D) : committedFirst L logN rt = committed L logN rt := by
  funext i
  have h1 : 1 ≤ 2 ^ logN + i := le_add_right Nat.one_le_two_pow
  have key : ∀ v, committedFirst L logN rt i = some v ↔ Opened (hashes L) logN rt i v := fun v => by
    simp only [committedFirst, Option.bind_eq_some_iff, digestAt_iff hn hi h1, firstLeaf_iff hn hi,
      Opened, and_comm]
  cases e : committedFirst L logN rt i with
  | some v => exact (committedIn_eq hi ((key v).1 e)).symm
  | none =>
    rw [committed, committedIn, dif_neg]
    rintro ⟨v, hv⟩
    rw [(key v).2 hv] at e; cases e
end First

section Sound
variable [Fintype X] [Nonempty X] [Fintype D] [Nonempty D]
  {P : Iop St Wit Coins Msg Part Leaf X} {Rel : St → Wit → Prop} {ε : ℕ → ℝ≥0∞} {a : ℕ}
  {εm : ℝ≥0∞}

/-- `sound_rom` for the extractor that follows the oldest entries. -/
theorem sound_first (r : Rbr P Rel ε a) {l g : ℕ} (hp : PosOk P.grind P.pos P.logN l g)
    (hε : ∀ i < P.n, ε i ≤ εm) (hq : epsQuery (2 ^ P.logN) l a g ≤ εm)
    {α : Type} {c : Comp (Q St Msg Leaf D) (Ans St Msg Leaf D X) α} {T : ℕ} (hc : c.QBound T) :
    Pr (c.run (ro (unif (Ans St Msg Leaf D X))) []) (fun o => ∃ L, L <:+ o.2 ∧ ∃ st π,
      Log.evalLog L (P.verify romOracle st π) = some true ∧
      ¬ Rel st (r.ext st (committedFirst L P.logN π.rt) π.msgs (loggedChallenges L st π)))
      ≤ T * εm + 3 * T ^ 2 / (Fintype.card D : ℝ≥0∞) := by
  refine le_trans (Pr_mono _ (F := fun o => ∃ L, L <:+ o.2 ∧ (Late L ∨ Bad r L))
    fun o ho ⟨L, hL, st, π, hv, hr⟩ => ⟨L, hL, ?_⟩) ?_
  · by_cases hl : Late L
    · exact .inl hl
    have hn : List.NodupKeys L := (run_ro_nodup _ c [] List.nodupKeys_nil o ho).sublist hL.sublist
    rw [committedFirst_eq hn (inj_of_not_late hl)] at hr
    exact .inr ⟨st, π, hv, hr⟩
  have hB : ∀ L : NLog St Msg Leaf D X, Late L ∨ Bad r L → 1 ≤ pot r L := fun L h =>
    h.elim (fun h => (pot_late r h).ge) (pot_bad r hp)
  refine (ever_le _ (fun _ => 1) (pot r) _ T (εm + 3 * T / (Fintype.card D : ℝ≥0∞))
    hB (pot_le_one r) (fun L q hw hf => ?_) hc [] (by simp [logWeight])
    fun L hL hb => ?_).trans (le_of_eq ?_)
  · refine (pot_step r hp hε hq L q hf).trans ?_
    have : L.length + 1 ≤ T := by simpa [logWeight] using hw
    rw [Nat.cast_one, one_mul, Nat.cast_mul, Nat.cast_ofNat]
    gcongr
  · have := hB _ hb
    rw [List.suffix_nil.1 hL, pot_nil] at this
    simp at this
  · rw [pot_nil, zero_add, mul_add, div_eq_mul_inv, div_eq_mul_inv]; ring
end Sound

/-! ### Going down from the root -/
section Back
variable {f g : ℕ → D → D → Option D} {B : ℕ} {G : D → Prop}
  (h : ∀ i a b d, i < B → f i a b = some d → G d → g i a b = some d ∧ G a ∧ G b)
include h
open Merkle

theorem parent_back {i a c d} (hi : i < B) (e : parent f i a c = some d) (hd : G d) :
    parent g i a c = some d ∧ G a := by
  unfold parent at e ⊢
  split_ifs at e ⊢
  · exact ⟨(h _ _ _ _ (by omega) e hd).1, (h _ _ _ _ (by omega) e hd).2.1⟩
  · exact ⟨(h _ _ _ _ (by omega) e hd).1, (h _ _ _ _ (by omega) e hd).2.2⟩

theorem rootLevel_back {cur next : List (ℕ × D)} {s s' : List D} (hb : ∀ x ∈ cur, x.1 < B)
    (e : rootLevel f cur s = some (some (next, s'))) : (∀ y ∈ next, y.1 < B) ∧
    ((∀ y ∈ next, G y.2) → rootLevel g cur s = some (some (next, s')) ∧ ∀ x ∈ cur, G x.2) := by
  fun_induction rootLevel f cur s generalizing next s' with
  | case1 => cases e; simp [rootLevel]
  | case2 => simp at e
  | case3 x c s =>
    simp only [Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq,
      Prod.mk.injEq] at e
    obtain ⟨d, e, rfl, rfl⟩ := e
    have hx := hb x (by simp)
    refine ⟨by simp; omega, fun hG => ?_⟩
    obtain ⟨p1, p2⟩ := parent_back h hx e (hG _ (List.mem_singleton_self _))
    simp [rootLevel, p1, p2]
  | case4 x y r s hc ih =>
    simp only [Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq,
      Option.map_eq_some_iff, Prod.mk.injEq] at e
    obtain ⟨d, e, o, e', ⟨n, t⟩, rfl, rfl, rfl⟩ := e
    have hx := hb x (by simp)
    obtain ⟨i1, i2⟩ := ih (fun z hz => hb z (by simp [hz])) e'
    refine ⟨List.forall_mem_cons.2 ⟨by dsimp only; omega, i1⟩, fun hG => ?_⟩
    obtain ⟨p1, p2, p3⟩ := h _ _ _ _ (by omega) e (hG _ List.mem_cons_self)
    obtain ⟨j1, j2⟩ := i2 fun z hz => hG z (List.mem_cons_of_mem _ hz)
    refine ⟨?_, List.forall_mem_cons.2 ⟨p2, List.forall_mem_cons.2 ⟨p3, j2⟩⟩⟩
    rw [rootLevel.eq_def g]; dsimp only; rw [if_pos hc]
    simp [p1, j1]
  | case5 => simp at e
  | case6 x y r hc c s ih =>
    simp only [Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq,
      Option.map_eq_some_iff, Prod.mk.injEq] at e
    obtain ⟨d, e, o, e', ⟨n, t⟩, rfl, rfl, rfl⟩ := e
    have hx := hb x (by simp)
    obtain ⟨i1, i2⟩ := ih (fun z hz => hb z (List.mem_cons_of_mem _ hz)) e'
    refine ⟨List.forall_mem_cons.2 ⟨by dsimp only; omega, i1⟩, fun hG => ?_⟩
    obtain ⟨p1, p2⟩ := parent_back h hx e (hG _ List.mem_cons_self)
    obtain ⟨j1, j2⟩ := i2 fun z hz => hG z (List.mem_cons_of_mem _ hz)
    refine ⟨?_, List.forall_mem_cons.2 ⟨p2, j2⟩⟩
    rw [rootLevel.eq_def g]; dsimp only; rw [if_neg hc]
    simp [p1, j1]

theorem climb_back {k} {cur fin : List (ℕ × D)} {s s' : List D} (hb : ∀ x ∈ cur, x.1 < B)
    (e : climb f k cur s = some (some (fin, s'))) (hG : ∀ y ∈ fin, G y.2) :
    climb g k cur s = some (some (fin, s')) ∧ ∀ x ∈ cur, G x.2 := by
  induction k generalizing cur s with
  | zero => cases e; exact ⟨rfl, hG⟩
  | succ k ih =>
    simp only [climb, Option.bind_eq_bind, Option.bind_eq_some_iff] at e
    obtain ⟨_ | ⟨n, t⟩, e1, e2⟩ := e
    · simp at e2
    obtain ⟨i1, i2⟩ := rootLevel_back h hb e1
    obtain ⟨j1, j2⟩ := ih i1 e2
    exact ⟨by simp [climb, (i2 j2).1, j1], (i2 j2).2⟩

theorem root_back {logN} {o : List (ℕ × D)} {s : List D} {r : D}
    (hb : ∀ x ∈ o, 2 ^ logN + x.1 < B) (e : Merkle.root f logN o s = some (some r)) (hG : G r) :
    Merkle.root g logN o s = some (some r) ∧ ∀ x ∈ o, G x.2 := by
  simp only [Merkle.root, Option.bind_eq_bind, Option.bind_eq_some_iff] at e
  obtain ⟨w, e1, e2⟩ := e
  split at e2
  · rename_i x
    obtain rfl : x.2 = r := by simpa using e2
    obtain ⟨j1, j2⟩ := climb_back h (List.forall_mem_map.2 hb) e1 (by simpa using hG)
    exact ⟨by simp only [Merkle.root, j1]; rfl, 
      fun p hp => j2 (2 ^ logN + p.1, p.2) (List.mem_map.2 ⟨p, hp, rfl⟩)⟩
  · simp at e2
end Back

/-! ### The two stages -/
section Stages
variable {m : Type → Type*} [Monad m] (P : Iop St Wit Coins Msg Part Leaf X)
  (O : Oracle m St Msg Leaf D X)

/-- The calls before the opening: the round challenges and the query stream. -/
def preI (st : St) (π : Proof Msg Part D) : m (List X × X) := do
  let h₀ ← O.hash (.init st)
  let h₁ ← O.hash (.root h₀ π.rt)
  let hx ← Iop.replay O h₁ [] π.msgs
  let x ← O.xof (.query hx.1 π.nonce)
  pure (hx.2, x)

/-- Do the opened leaves lead to the root? -/
def walkI (st : St) (π : Proof Msg Part D) (w : List X × X) : m Bool :=
  match P.pos w.2 with
  | none => pure false
  | some S => do
    let opened ← (S.zip π.parts).mapM fun ip => do
      let d ← O.hash (.leaf (2 ^ P.logN + ip.1) (P.derive st π.msgs w.1 ip.1 ip.2))
      pure (ip.1, d)
    let r ← Merkle.root (fun i a b => O.hash (.node i a b)) P.logN opened π.sibs
    pure (decide (r = some π.rt))

theorem verify_stages [LawfulMonad m] (st π) : ∃ rest : List X × X → Bool,
    P.verify O st π = preI O st π >>= fun w => (· && rest w) <$> walkI P O st π w := by
  refine ⟨fun w => decide (π.msgs.length = P.n) &&
    decide (π.parts.length = ((P.pos w.2).getD []).length) && P.grind w.2 &&
    P.check st π.msgs w.1, ?_⟩
  simp only [Iop.verify, preI, bind_assoc, pure_bind, walkI]
  congr 1; funext h₀; congr 1; funext h₁; congr 1; funext hx; congr 1; funext x
  cases P.pos x with
  | none => simp
  | some S =>
    simp only [map_bind, map_pure, Option.getD_some]
    congr 1; funext o; congr 1; funext r; congr 1
    cases decide (r = some π.rt) <;> simp

variable {n : Type → Type*} [Monad n] {O} {O' : Oracle n St Msg Leaf D X} {S : Merkle.Sim m n}

theorem Oracle.Rel.preI (h : Oracle.Rel S O O') (st π) :
    S.rel (preI O st (π : Proof Msg Part D)) (preI O' st π) :=
  S.bind (h.hash _) fun _ => S.bind (h.hash _) fun _ => S.bind (h.replay ..) fun _ =>
    S.bind (h.xof _) fun _ => S.pure _

theorem Oracle.Rel.walkI [LawfulMonad m] [LawfulMonad n] (h : Oracle.Rel S O O') (st π w) :
    S.rel (walkI P O st π w) (walkI P O' st π w) := by
  unfold Nizk.walkI
  split
  · exact S.pure _
  · exact S.bind (sim_mapM S (fun _ => S.bind (h.hash _) fun _ => S.pure _) _) fun _ =>
      S.bind (S.root (fun _ _ _ => h.hash _) ..) fun _ => S.pure _

theorem cost_replay {w : Q St Msg Leaf D → ℕ} {k} (hx : ∀ q, w (.inr q) ≤ k)
    (ha : ∀ i h m, w (.inl (.absorb i h m)) ≤ k) (h xs ms) :
    (Iop.replay (romOracle (X := X)) h xs ms).Cost w (2 * ms.length * k) := by
  induction ms generalizing h xs with
  | nil => exact .pure _ _
  | cons a ms ih =>
    exact .bind' ((Comp.Cost.ask _).mono (hx _)) (fun _ => .bind ((Comp.Cost.ask _).mono (ha ..))
      fun _ => ih ..) (by simp; nlinarith)

theorem cost_preI {w : Q St Msg Leaf D → ℕ} {k} (hx : ∀ q, w (.inr q) ≤ k)
    (ha : ∀ i h m, w (.inl (.absorb i h m)) ≤ k) (hi : ∀ s, w (.inl (.init s)) ≤ k)
    (hr : ∀ a b, w (.inl (.root a b)) ≤ k) (st) (π : Proof Msg Part D) :
    (preI (romOracle (X := X)) st π).Cost w ((2 * π.msgs.length + 3) * k) :=
  .bind' ((Comp.Cost.ask _).mono (hi _)) (fun _ => .bind ((Comp.Cost.ask _).mono (hr ..)) fun _ =>
    .bind (cost_replay hx ha ..) fun _ => .bind (m := 0) ((Comp.Cost.ask _).mono (hx _)) fun _ =>
      .pure _ _) (by nlinarith)

theorem qbound_walkI {l : ℕ} (hl : ∀ x S, P.pos x = some S → S.length ≤ l) (st π w) :
    (walkI P (romOracle (D := D)) st π w).QBound (l * (P.logN + 1)) := by
  let G := gradedCost (Ans St Msg Leaf D X) fun _ => 1
  have hh : ∀ q, G.le ((romOracle (X := X)).hash q) 1 := fun q =>
    cost_ask (R := Ans St Msg Leaf D X) (Sum.inl q)
  change G.le _ _
  unfold walkI
  split
  · exact G.pure ..
  · rename_i S hS
    have h1 : (S.zip π.parts).length ≤ l := (by simp : _ ≤ S.length).trans (hl _ S hS)
    refine G.mono (graded_mapM G (k := (S.zip π.parts).length * P.logN + 0)
      (fun _ => G.bind (k := 0) (hh _) fun _ => G.pure ..) _ fun r hr =>
      G.bind (hr ▸ G.root (fun _ _ _ => hh _) ..) fun _ => G.pure ..) ?_
    nlinarith [Nat.mul_le_mul_right P.logN h1]

theorem mapM_back {α β : Type} {f g : α → Option β} {G : β → Prop} {l : List α}
    (h : ∀ a ∈ l, ∀ b, f a = some b → G b → g a = some b) {o} (e : l.mapM f = some o)
    (hG : ∀ b ∈ o, G b) : l.mapM g = some o := by
  induction l generalizing o with
  | nil => exact e
  | cons a l ih =>
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at e ⊢
    obtain ⟨b, e1, o, e2, rfl⟩ := e
    exact ⟨b, h a (by simp) b e1 (hG b (by simp)), o,
      ih (fun a ha => h a (by simp [ha])) e2 fun b hb => hG b (by simp [hb]), rfl⟩

theorem mapM_mem {α β : Type} {f : α → Option β} {l : List α} {o} (e : l.mapM f = some o) :
    ∀ b ∈ o, ∃ a ∈ l, f a = some b := by
  induction l generalizing o with
  | nil => cases e; simp
  | cons a l ih =>
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at e
    obtain ⟨b, e1, o, e2, rfl⟩ := e
    refine List.forall_mem_cons.2 ⟨⟨a, by simp, e1⟩, fun c hc => ?_⟩
    obtain ⟨x, h1, h2⟩ := ih e2 c hc
    exact ⟨x, by simp [h1], h2⟩

/-- A walk that succeeds on `L'` succeeds on `Λ` if the entries whose digests `Λ` or the root
mention are in `Λ`. -/
theorem walkI_back (hN : P.logN < 32) (hS : ∀ x S, P.pos x = some S → ∀ i ∈ S, i < 2 ^ P.logN)
    {Λ L' : NLog St Msg Leaf D X} {st π w}
    (h : ∀ q d, isTree (.inl q : Q St Msg Leaf D) = true → hashes L' q = some d →
      d ∈ π.rt :: Λ.flatMap (fun e => match e with | ⟨.inl q, _⟩ => q.refs | _ => []) →
      hashes Λ q = some d)
    (e : walkI P (logOracle L') st π w = some true) : walkI P (logOracle Λ) st π w = some true := by
  unfold walkI at e ⊢
  split at e
  · simp at e
  rename_i S hp
  have hB : ∀ i ∈ S, 2 ^ P.logN + i < 2 ^ 32 := fun i hi => by
    have := hS _ S hp i hi
    have : 2 ^ (P.logN + 1) ≤ 2 ^ 32 := Nat.pow_le_pow_right (by norm_num) hN
    omega
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq,
    decide_eq_true_eq] at e ⊢
  obtain ⟨o, e1, r, e2, rfl⟩ := e
  obtain ⟨j1, j2⟩ := root_back (B := 2 ^ 32) (g := fun i a b => hashes Λ (.node i a b))
    (G := (· ∈ π.rt :: Λ.flatMap (fun e => match e with | ⟨.inl q, _⟩ => q.refs | _ => [])))
    (fun i a b d hi e hd => by
      have e' := h (.node i a b) d (by simpa [isTree] using hi) e hd
      have : ∀ c ∈ [a, b], c ∈ π.rt :: Λ.flatMap
          (fun e => match e with | ⟨.inl q, _⟩ => q.refs | _ => []) := fun c hc =>
        List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨_, Log.mem_of_get e', hc⟩)
      exact ⟨e', this a (by simp), this b (by simp)⟩)
    (fun x hx => by
      obtain ⟨ip, h1, h2⟩ := mapM_mem e1 x hx
      simp only [Option.bind_eq_some_iff, Option.some.injEq] at h2
      obtain ⟨d, -, rfl⟩ := h2
      exact hB _ (List.of_mem_zip h1).1) e2 List.mem_cons_self
  refine ⟨o, mapM_back (fun ip h1 b h2 hb => ?_) e1 j2, _, j1, rfl⟩
  simp only [Option.bind_eq_some_iff, Option.some.injEq] at h2 ⊢
  obtain ⟨d, h2, rfl⟩ := h2
  exact ⟨d, h _ d (by simpa [isTree] using hB _ (List.of_mem_zip h1).1) h2 hb, rfl⟩

variable [Fintype X] [Nonempty X] [Fintype D] [Nonempty D]

/-- A new hash value falls in the list `ds` rarely. -/
theorem hit_le {α} {c : Comp (Q St Msg Leaf D) (Ans St Msg Leaf D X) α} {n} (hc : c.QBound n)
    (L : NLog St Msg Leaf D X) (ds : List D) :
    Pr (c.run (ro (unif (Ans St Msg Leaf D X))) L)
      (fun o => ∃ q d, hashes L q = none ∧ hashes o.2 q = some d ∧ d ∈ ds)
      ≤ n * (ds.length / (Fintype.card D : ℝ≥0∞)) := by
  refine Comp.run_hazard (w := fun _ => 1) (v := fun _ => 0) (fun _ _ => True)
    (fun L' : NLog St Msg Leaf D X => ∃ q d, hashes L q = none ∧ hashes L' q = some d ∧ d ∈ ds)
    (fun _ _ _ _ _ _ _ => .inr trivial) (fun q _ s _ hb => ?_) hc (Comp.Cost.zero c) L trivial
    (fun ⟨q, d, h1, h2, _⟩ => by simp [h1] at h2)
  rw [Nat.cast_one, one_mul]
  cases e : s.get q with
  | some r => rw [ro_of_some _ e, pr_eq_zero (by simpa using hb)]; exact zero_le
  | none =>
    rw [ro_of_none _ e, Pr_map]
    rcases q with q | q
    · refine le_trans (Pr_mono _ (F := (· ∈ ds.toFinset)) fun r _ ⟨q', d, h1, h2, h3⟩ => ?_)
        (Pr_mem_le (X := D) _ _ (List.toFinset_card_le _))
      by_cases h : q' = q
      · subst h
        rw [hashes_cons_self] at h2
        cases h2; exact List.mem_toFinset.2 h3
      · rw [hashes_cons_ne _ _ h] at h2
        exact absurd ⟨q', d, h1, h2, h3⟩ hb
    · rw [pr_eq_zero (fun r _ => by rw [hashes_cons_inr]; exact hb)]; exact zero_le

/-- The verifier rarely accepts when `Λ`, the tree entries of `L`, does not open the proof. -/
theorem miss_le {l g : ℕ} (hp : PosOk P.grind P.pos P.logN l g) (hN : P.logN < 32)
    {Λ L : NLog St Msg Leaf D X} (hk : ∀ q, Λ.get q = if isTree q then L.get q else none)
    {st π w} (h1 : L.evalLog (preI romOracle st π) = some w)
    (h2 : Λ.evalLog (walkI P romOracle st π w) ≠ some true) :
    Pr ((P.verify romOracle st π).run (ro (unif (Ans St Msg Leaf D X))) L) (·.1 = true)
      ≤ (l * (P.logN + 1) * (2 * Λ.length + 1) : ℕ) / (Fintype.card D : ℝ≥0∞) := by
  obtain ⟨rest, e⟩ := verify_stages P (romOracle (D := D)) st π
  rw [e, Comp.run_bind, run_ro_of_evalLog _ h1, PMF.pure_bind, Comp.run_map, Pr_map]
  set ds := π.rt :: Λ.flatMap (fun e => match e with | ⟨.inl q, _⟩ => q.refs | _ => [])
  have hds : ds.length ≤ 2 * Λ.length + 1 := by
    refine Nat.succ_le_succ ?_
    clear * -
    induction Λ with
    | nil => simp
    | cons e Λ ih =>
      rw [List.flatMap_cons, List.length_append, List.length_cons]
      rcases e with ⟨q | q, d⟩
      · have := length_refs q; dsimp only; omega
      · simp only [List.length_nil]; omega
  refine le_trans (Pr_mono _ fun o ho hb => ?_) ((hit_le (qbound_walkI P
    (fun x S e => (hp.shape x S e).1.le) st π w) L ds).trans ?_)
  · by_contra hh
    have hw : o.1 = true := (Bool.and_eq_true_iff.1 hb).1
    have ev := run_evalLog (rel_det.walkI P st π w) ho
    rw [hw, show o.2.evalLog _ = _ from (rel_log o.2).walkI P st π w] at ev
    refine h2 (((rel_log Λ).walkI P st π w).trans
      (walkI_back P hN (fun x S e => (hp.shape x S e).2.2) (fun q d t a b => ?_) ev))
    rw [hashes, hk, if_pos t]
    cases e : L.get (.inl q) with
    | none => exact absurd ⟨q, d, e, a, b⟩ hh
    | some d' => exact ((run_extends ho).1 _ _ e).symm.trans a
  · rw [Nat.cast_mul (l * _), mul_div_assoc]
    gcongr
end Stages

end Sylvanite.Nizk
