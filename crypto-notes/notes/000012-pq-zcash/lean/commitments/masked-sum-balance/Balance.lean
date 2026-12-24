import Codes
import Rewinding
/-! The transaction, the relation of a part, the validators' rules, and Theorem 1. -/
namespace MaskedSum
open Finset BigOperators

namespace Forest
variable {X : Type*}

def append : Forest X → Forest X → Forest X
  | nil, b => b
  | cons x s r, b => cons x s (r.append b)

def join : List (Forest X) → Forest X
  | [] => nil
  | a :: l => a.append (join l)

def take : ℕ → Forest X → Forest X
  | n + 1, cons x s r => cons x s (take n r)
  | _, _ => nil

def drop : ℕ → Forest X → Forest X
  | n + 1, cons _ _ r => drop n r
  | _, T => T

/-- Cut a list of trees into consecutive pieces with the given numbers of trees. -/
def cut : List ℕ → Forest X → List (Forest X)
  | [], _ => []
  | n :: l, T => T.take n :: cut l (T.drop n)
end Forest

/-- A term (±, a, β). -/
structure Term (A : Type*) where
  plus : Bool
  asset : A
  amount : ℕ

def Term.entry {A : Type*} (t : Term A) : A × ℤ := (t.asset, if t.plus then t.amount else -t.amount)

/-- The vector Σ n e_a of a list of entries (a, n). -/
noncomputable def total {A : Type*} (l : List (A × ℤ)) : A →₀ ℤ := (l.map fun e => Finsupp.single e.1 e.2).sum

/-- What the body says of a part: (d, c, N), each digest of c with the tag at which it is to be opened. -/
structure Header (Dig Tag : Type*) where
  d : Dig
  c : List (Dig × Tag)
  N : ℕ

/-- What a body says: the code, the entries of the public balance p, and the parts. -/
structure Body (Id : Type*) (A : Id → Type*) (Dig Tag : Type*) where
  code : Id
  p : List (A code × ℤ)
  parts : List (Header Dig Tag)

variable {X Dig Tag Γ Id : Type*} {f : ℕ} {A K M : Id → Type*} [∀ c, AddCommGroup (K c)] [∀ c, AddCommGroup (M c)]

/-- The fixed data of the scheme. The functions mask and terms are the binding condition: an opening of (d, c)
determines the mask and all the terms. Their types say that μ is a mask of the code and that the assets are in A. -/
structure Scheme (X Dig Tag Γ : Type*) (f : ℕ) (A K M : Id → Type*) [∀ c, AddCommGroup (K c)]
    [∀ c, AddCommGroup (M c)] extends Parse X Dig Tag f where
  body : Tag
  part : Tag
  code : ∀ c, Code (A c) (K c) (M c) Γ
  N : Id → ℕ
  vmax : Id → ℕ
  decode : List X → Body Id A Dig Tag
  mask : ∀ c, Forest X → M c
  terms : ∀ c, Forest X → List (Term (A c))

namespace Scheme
variable [DecidableEq Tag] (S : Scheme X Dig Tag Γ f A K M)

/-- The digests (d, c) that a part opens. -/
def fields (h : Header Dig Tag) : List (Dig × Tag) := (h.d, S.part) :: h.c

/-- The net value of an opening. -/
noncomputable def net (c : Id) (O : Forest X) : A c →₀ ℤ := total ((S.terms c O).map Term.entry)

/-! #### The puzzle -/

/-- The inputs with the tag of the body, from the root down. -/
def spine : Forest X → List X
  | .nil => []
  | .cons x s r => if S.tag x = S.body then x :: (spine s ++ spine r) else spine r

/-- The trees that hang below the body. -/
def below : Forest X → Forest X
  | .nil => .nil
  | .cons x s r => if S.tag x = S.body then (below s).append (below r) else .cons x s (below r)

/-- An opening T of y determines a body, an opening for each part, the total mask μ and the imbalance Δ. The challenge
γ is lucky if Δ ∈ B, Δ ≠ 0 and λ_γ(μ) + φ_γ(Δ) = 0. -/
def Lucky (T : Forest X) (γ : Γ) : Prop :=
  let b := S.decode (S.spine T)
  let O := (S.below T).cut (b.parts.map fun h => (S.fields h).length)
  let μ := (O.map (S.mask b.code)).sum
  let Δ := (O.map (S.net b.code)).sum - total b.p
  Δ ∈ (S.code b.code).B ∧ Δ ≠ 0 ∧ (S.code b.code).lam γ μ + (S.code b.code).phi γ Δ = 0

theorem lucky_le [Fintype Γ] {ε : ℝ} (h0 : 0 ≤ ε) (h : ∀ c, (S.code c).Sound ε) (T : Forest X) :
    pr (S.Lucky T) ≤ ε := by
  by_cases e : ∃ γ, S.Lucky T γ
  · obtain ⟨_, h1, h2, _⟩ := e
    exact (pr_mono fun γ h => h.2.2).trans (h _ _ h1 h2 _)
  · exact (pr_mono (q := fun _ => False) fun γ h => e ⟨γ, h⟩).trans (by simpa [pr] using h0)

/-! #### Transactions -/

variable (H : X → Dig)

/-- The chaining value of a list of blocks, last call first. -/
def link : List X → List (Dig × Tag)
  | [] => []
  | x :: _ => [(H x, S.body)]

/-- The marked fields of a block other than its chaining value. -/
def own (x : X) : List (Dig × Tag) := (S.marked x).filter (·.2 ≠ S.body)

/-- The blocks form a hash chain: each marks the digest of the block before it, and then its own fields. -/
def Chain : List X → Prop
  | [] => True
  | x :: xs => S.tag x = S.body ∧ S.marked x = S.link H xs ++ S.own x ∧ Chain xs

/-- The fields that the chain marks, first block first. -/
def chained : List X → List (Dig × Tag)
  | [] => []
  | x :: xs => chained xs ++ S.own x

/-- The statement (code, y, γ, d, c, N', z, t). -/
structure Stmt (K : Id → Type*) (Dig Tag Γ L : Type*) where
  code : Id
  y : Dig
  γ : Γ
  head : Header Dig Tag
  z : K code
  t : L

variable {L W Pf : Type*} (ledger : L → Forest X → W → Prop)

/-- The relation of a part, with witness (O, ω). The ledger relation is arbitrary. -/
structure Rel (s : Stmt K Dig Tag Γ L) (w : Forest X × W) : Prop where
  opens : S.Opens (fun x => some (H x)) w.1 (S.fields s.head)
  count : (S.terms s.code w.1).length = s.head.N
  range : ∀ t ∈ S.terms s.code w.1, t.amount ≤ S.vmax s.code
  masked : s.z = (S.code s.code).lam s.γ (S.mask s.code w.1) + (S.code s.code).phi s.γ (S.net s.code w.1)
  ledger : ledger s.t w.1 w.2

/-- A transaction: its digest, the blocks of its body, z₁ … z_{m-1}, and the ledger data and proof of each part. -/
structure Tx (L Pf : Type*) where
  y : Dig
  blocks : List X
  z : List (K (S.decode blocks).code)
  t : List L
  proofs : List Pf

variable {S}

abbrev Tx.body (tx : S.Tx L Pf) : Body Id A Dig Tag := S.decode tx.blocks

/-- The m statements under the challenge γ, with z_m = φ_γ(p) - Σ_{i<m} z_i. -/
noncomputable def Tx.stmts (tx : S.Tx L Pf) (γ : Γ) : List (Stmt K Dig Tag Γ L) :=
  List.zipWith3 (fun h z t => ⟨tx.body.code, tx.y, γ, h, z, t⟩) tx.body.parts
    (tx.z ++ [(S.code _).phi γ (total tx.body.p) - tx.z.sum]) tx.t

/-- The consensus rules other than γ = G(y) and the verification of proofs. -/
structure Tx.Checks (tx : S.Tx L Pf) : Prop where
  digest : S.link H tx.blocks = [(tx.y, S.body)]
  chain : S.Chain H tx.blocks
  marks : S.chained tx.blocks = tx.body.parts.flatMap S.fields
  distinct : (tx.body.parts.map (·.d)).Nodup
  range : ∀ e ∈ tx.body.p, |e.2| ≤ S.vmax tx.body.code
  count : (tx.body.parts.map (·.N)).sum + tx.body.p.length ≤ S.N tx.body.code
  lengths : tx.z.length + 1 = tx.body.parts.length ∧ tx.t.length = tx.body.parts.length

/-- Validators accept. Verify is the verifier of the proof system, an arbitrary predicate. -/
def Tx.Accepted (tx : S.Tx L Pf) (G : Dig → Γ) (Verify : Stmt K Dig Tag Γ L → Pf → Prop) : Prop :=
  tx.Checks H ∧ List.Forall₂ Verify (tx.stmts (G tx.y)) tx.proofs

/-- The extractor's output ws holds a witness for each statement. -/
def Tx.Extracted (tx : S.Tx L Pf) (G : Dig → Γ) (ws : List (Forest X × W)) : Prop :=
  List.Forall₂ (S.Rel H ledger) (tx.stmts (G tx.y)) ws

/-- Σ v_i = p over the integers. -/
def Tx.Balanced (tx : S.Tx L Pf) (ws : List (Forest X × W)) : Prop :=
  (ws.map fun w => S.net tx.body.code w.1).sum = total tx.body.p

/-- The adversary wins the balance game. -/
def Tx.Wins (tx : S.Tx L Pf) (G : Dig → Γ) (Verify : Stmt K Dig Tag Γ L → Pf → Prop) (ws : List (Forest X × W)) :
    Prop :=
  tx.Accepted H G Verify ∧ (¬ tx.Extracted H ledger G ws ∨ ¬ tx.Balanced ws)

variable (S) in
/-- Hang the trees T below a chain of blocks. -/
def glue : List X → Forest X → Forest X
  | [], _ => .nil
  | x :: xs, T => .cons x ((glue xs (T.take (S.chained xs).length)).append (T.drop (S.chained xs).length)) .nil

/-- The puzzle solver's output: y, and the parts' openings hung below the body. -/
def Tx.opening (tx : S.Tx L Pf) (ws : List (Forest X × W)) : Dig × Forest X :=
  (tx.y, S.glue tx.blocks (.join (ws.map (·.1))))

/-- The puzzle solver that runs E, the adversary followed by the extractor. -/
def solver (E : Alg Dig Γ (S.Tx L Pf × List (Forest X × W))) : Alg Dig Γ (Dig × Forest X) :=
  E.map fun o => o.1.opening o.2

/-! #### Proofs -/
section
variable {P : Parse X Dig Tag f} {H : X → Option Dig}
omit [DecidableEq Tag]

theorem opens_append : ∀ {a b : Forest X} {l l'}, P.Opens H a l → P.Opens H b l' → P.Opens H (a.append b) (l ++ l')
  | .nil, _, [], _, _, h => h
  | .cons .., _, _ :: _, _, ⟨a, b, c, d⟩, h => ⟨a, b, c, opens_append d h⟩

theorem opens_split : ∀ {l l'} {T : Forest X}, P.Opens H T (l ++ l') →
    P.Opens H (T.take l.length) l ∧ P.Opens H (T.drop l.length) l'
  | [], _, .nil, h => ⟨trivial, h⟩
  | [], _, .cons .., h => ⟨trivial, h⟩
  | _ :: _, _, .cons .., ⟨a, b, c, d⟩ => ⟨⟨a, b, c, (opens_split d).1⟩, (opens_split d).2⟩

theorem take_append_drop : ∀ (n : ℕ) (T : Forest X), (T.take n).append (T.drop n) = T
  | 0, .nil | 0, .cons .. | _ + 1, .nil => rfl
  | n + 1, .cons x s r => congrArg (Forest.cons x s) (take_append_drop n r)

theorem take_drop_append : ∀ {a : Forest X} {l} (b : Forest X), P.Opens H a l →
    (a.append b).take l.length = a ∧ (a.append b).drop l.length = b
  | .nil, [], .nil, _ | .nil, [], .cons .., _ => ⟨rfl, rfl⟩
  | .cons x s _, _ :: _, b, ⟨_, _, _, d⟩ =>
    ⟨congrArg (Forest.cons x s) (take_drop_append b d).1, (take_drop_append b d).2⟩

theorem append_nil : ∀ a : Forest X, a.append .nil = a
  | .nil => rfl
  | .cons x s r => congrArg (Forest.cons x s) (append_nil r)

theorem append_assoc : ∀ a b c : Forest X, (a.append b).append c = a.append (b.append c)
  | .nil, _, _ => rfl
  | .cons x s r, b, c => congrArg (Forest.cons x s) (append_assoc r b c)
end

theorem spine_append : ∀ a b : Forest X, S.spine (a.append b) = S.spine a ++ S.spine b
  | .nil, _ => rfl
  | .cons x s r, b => by simp only [Forest.append, spine, spine_append r b]; split_ifs <;> simp

theorem below_append : ∀ a b : Forest X, S.below (a.append b) = (S.below a).append (S.below b)
  | .nil, _ => rfl
  | .cons x s r, b => by
    simp only [Forest.append, below, below_append r b]; split_ifs <;> simp [append_assoc, Forest.append]

theorem no_body {H : X → Option Dig} : ∀ {T : Forest X} {l}, S.Opens H T l → (∀ e ∈ l, e.2 ≠ S.body) →
    S.spine T = [] ∧ S.below T = T
  | .nil, [], _, _ => ⟨rfl, rfl⟩
  | .cons x s r, e :: l, ⟨a, _, _, d⟩, h => by
    have := no_body d fun e he => h e (List.mem_cons_of_mem _ he)
    have n : S.tag x ≠ S.body := a ▸ h e List.mem_cons_self
    simp [spine, below, n, this]

theorem glue_spec : ∀ (xs : List X) (T : Forest X), S.Chain H xs → S.Opens (fun x => some (H x)) T (S.chained xs) →
    S.Opens (fun x => some (H x)) (S.glue xs T) (S.link H xs) ∧ S.spine (S.glue xs T) = xs ∧
      S.below (S.glue xs T) = T
  | [], .nil, _, _ => ⟨trivial, rfl, rfl⟩
  | x :: xs, T, ⟨a, b, c⟩, h => by
    obtain ⟨h1, h2⟩ := opens_split h
    obtain ⟨g1, g2, g3⟩ := glue_spec xs _ c h1
    obtain ⟨n1, n2⟩ := no_body h2 fun e he => by simpa using (List.mem_filter.1 he).2
    refine ⟨⟨a, rfl, b ▸ opens_append g1 h2, trivial⟩, ?_, ?_⟩
    · simp [glue, spine, a, spine_append, g2, n1]
    · simp [glue, below, a, below_append, g3, n2, append_nil, take_append_drop]

theorem total_append {A : Type*} (a b : List (A × ℤ)) : total (a ++ b) = total a + total b := by simp [total]

theorem total_neg {A : Type*} (a : List (A × ℤ)) : total (a.map fun e => (e.1, -e.2)) = -total a := by
  induction a with
  | nil => simp [total]
  | cons e a ih => simp only [total, List.map_cons, List.sum_cons] at *; rw [ih, Finsupp.single_neg]; abel

theorem parts_spec (c : Id) (y : Dig) (γ : Γ) : ∀ (hs : List (Header Dig Tag)) (zs : List (K c)) (ts : List L)
    (ws : List (Forest X × W)), zs.length = hs.length → ts.length = hs.length →
    List.Forall₂ (S.Rel H ledger) (List.zipWith3 (fun h z t => ⟨c, y, γ, h, z, t⟩) hs zs ts) ws →
    S.Opens (fun x => some (H x)) (.join (ws.map (·.1))) (hs.flatMap S.fields) ∧
    (Forest.join (ws.map (·.1))).cut (hs.map fun h => (S.fields h).length) = ws.map (·.1) ∧
    zs.sum = (S.code c).lam γ (ws.map fun w => S.mask c w.1).sum + (S.code c).phi γ (ws.map fun w => S.net c w.1).sum ∧
    ∃ l : List (A c × ℤ), l.length = (hs.map (·.N)).sum ∧ (∀ e ∈ l, |e.2| ≤ S.vmax c) ∧
      total l = (ws.map fun w => S.net c w.1).sum
  | [], [], [], _, _, _, .nil => ⟨trivial, rfl, by simp, [], rfl, by simp, rfl⟩
  | h :: hs, z :: zs, t :: ts, w :: ws, e1, e2, .cons r rs => by
    obtain ⟨a, b, d, l, l1, l2, l3⟩ := parts_spec c y γ hs zs ts ws (by simpa using e1) (by simpa using e2) rs
    have td := take_drop_append (Forest.join (ws.map (·.1))) r.opens
    refine ⟨opens_append r.opens a, ?_, ?_, (S.terms c w.1).map Term.entry ++ l, ?_, ?_, ?_⟩
    · simp only [List.map_cons, Forest.join, Forest.cut]
      rw [td.1, td.2, b]
    · have := r.masked
      simp only [List.map_cons, List.sum_cons, map_add, d] at this ⊢
      rw [this]; abel
    · have := r.count
      simp_all
    · intro e he
      rcases List.mem_append.1 he with he | he
      · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 he
        have := r.range u hu
        simp only [Term.entry]; split_ifs <;> simpa using this
      · exact l2 e he
    · simp [total_append, l3, net]

/-- The deterministic content of Theorem 1(a) and of the corollary on stripping: the checks, witnesses for all the
statements and Σ v_i ≠ p give an opening of y for which γ is lucky, whatever γ is. -/
theorem solution_of_unbalanced (fits : ∀ c, (S.code c).Fits (S.N c) (S.vmax c)) (tx : S.Tx L Pf) (γ : Γ)
    (ws : List (Forest X × W)) (hc : tx.Checks H) (he : List.Forall₂ (S.Rel H ledger) (tx.stmts γ) ws)
    (hb : ¬ tx.Balanced ws) :
    S.Opens (fun x => some (H x)) (tx.opening ws).2 [(tx.y, S.body)] ∧ S.Lucky (tx.opening ws).2 γ := by
  obtain ⟨a, b, d, l, l1, l2, l3⟩ := parts_spec H ledger _ _ _ _ _ _ ws (by simpa using hc.lengths.1) hc.lengths.2 he
  obtain ⟨g1, g2, g3⟩ := glue_spec H tx.blocks _ hc.chain (hc.marks ▸ a)
  refine ⟨hc.digest ▸ g1, ?_⟩
  unfold Lucky Tx.opening
  rw [g2, g3]
  simp only [b, List.map_map, Function.comp_def]
  refine ⟨?_, sub_ne_zero.2 hb, ?_⟩
  · have := fits _ (l ++ tx.body.p.map fun e => (e.1, -e.2)) (by simpa [l1] using hc.count) fun e he => by
      rcases List.mem_append.1 he with he | he
      · exact l2 e he
      · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 he
        simpa using hc.range u hu
    rw [← l3, sub_eq_add_neg, ← total_neg, ← total_append]
    exact this
  · rw [map_sub, ← add_sub_assoc, ← d]
    simp

omit [DecidableEq Tag] in
/-- Completeness of rule 5: if the values balance and the masks cancel, the z_m that validators set is the masked value
of the last part. -/
theorem last_value (tx : S.Tx L Pf) (γ : Γ) (ws : List (Forest X × W)) (w : Forest X × W) (hb : tx.Balanced (ws ++ [w]))
    (hμ : ((ws ++ [w]).map fun w => S.mask tx.body.code w.1).sum = 0) :
    let z := fun w : Forest X × W => (S.code _).lam γ (S.mask tx.body.code w.1) + (S.code _).phi γ (S.net _ w.1)
    tx.z = ws.map z → tx.stmts γ =
      List.zipWith3 (fun h z t => ⟨tx.body.code, tx.y, γ, h, z, t⟩) tx.body.parts ((ws ++ [w]).map z) tx.t := by
  intro z hz
  have : ((ws ++ [w]).map z).sum = (S.code _).phi γ (total tx.body.p) := by
    rw [List.sum_map_add, ← hb, map_list_sum, List.map_map, ← zero_add (List.sum (List.map (_ ∘ _) _)),
      ← ((S.code _).lam γ).map_zero, ← hμ, map_list_sum, List.map_map]
    rfl
  rw [Tx.stmts, ← this, hz]; simp

variable {Ω : Type*} (Verify : Ω → Stmt K Dig Tag Γ L → Pf → Prop)

/-- Theorem 1(a). The adversary's transaction, the extractor's output, G and the verifier are arbitrary functions of
a point of a probability space. -/
theorem balance_puzzle (fits : ∀ c, (S.code c).Fits (S.N c) (S.vmax c)) [MeasurableSpace Ω]
    (Pr : MeasureTheory.Measure Ω) (G : Ω → Dig → Γ) (tx : Ω → S.Tx L Pf) (ws : Ω → List (Forest X × W)) :
    Pr {ω | (tx ω).Wins H ledger (G ω) (Verify ω) (ws ω)} ≤
      Pr {ω | (tx ω).Accepted H (G ω) (Verify ω) ∧ ¬ (tx ω).Extracted H ledger (G ω) (ws ω)} +
      Pr {ω | Solution S.toParse S.body S.Lucky (fun x => some (H x)) (fun y => some (G ω y))
        ((tx ω).opening (ws ω)).1 ((tx ω).opening (ws ω)).2} := by
  refine (MeasureTheory.measure_mono fun ω h => ?_).trans (MeasureTheory.measure_union_le _ _)
  by_cases e : (tx ω).Extracted H ledger (G ω) (ws ω)
  · have := solution_of_unbalanced H ledger fits _ _ _ h.1.1 e (h.2.resolve_left (not_not.2 e))
    exact .inr ⟨this.1, _, rfl, this.2⟩
  · exact .inl ⟨h.1, e⟩

variable [Fintype Dig] [DecidableEq Dig] [Fintype Γ] [Nonempty Γ]

/-- Theorem 1(a) and (d) joined: H is any function, G is uniform, and E runs the adversary and then the extractor, with
coins ω and at most q queries to G, among them one to y. The coins include the proof system's own oracle. -/
theorem balance {ε : ℝ} (h0 : 0 ≤ ε) (sound : ∀ c, (S.code c).Sound ε)
    (fits : ∀ c, (S.code c).Fits (S.N c) (S.vmax c)) [Fintype Ω] [Nonempty Ω] (q : ℕ)
    (E : Ω → Alg Dig Γ (S.Tx L Pf × List (Forest X × W))) (hq : ∀ ω, (E ω).AtMost q)
    (hask : ∀ ω G, ((E ω).run G).1.y ∈ (E ω).asked G) :
    pr (fun ((ω, G) : Ω × (Dig → Γ)) => ((E ω).run G).1.Wins H ledger G (Verify ω) ((E ω).run G).2) ≤
      pr (fun ((ω, G) : Ω × (Dig → Γ)) =>
        ((E ω).run G).1.Accepted H G (Verify ω) ∧ ¬ ((E ω).run G).1.Extracted H ledger G ((E ω).run G).2) +
      (q * ε + √(q * pr fun ((ω, G, G') : Ω × (Dig → Γ) × (Dig → Γ)) =>
        Finds H (solver (E ω)) G G')) := by
  have := puzzle_rewinding S.toParse S.body S.Lucky (S.lucky_le h0 sound) H q (fun ω => solver (E ω))
    (fun ω => Alg.atMost_map _ _ _ (hq ω)) (fun ω G => by simpa [solver, Tx.opening] using hask ω G)
  refine le_trans (pr_or_le ?_) (add_le_add le_rfl this)
  rintro ⟨ω, G⟩ h
  by_cases e : ((E ω).run G).1.Extracted H ledger G ((E ω).run G).2
  · have := solution_of_unbalanced H ledger fits _ _ _ h.1.1 e (h.2.resolve_left (not_not.2 e))
    exact .inr (by simpa [Solution, solver, Tx.opening] using this)
  · exact .inl ⟨h.1, e⟩

/-- Theorem 1(b) for the puzzle of transactions. -/
theorem balance_ideal [Fintype X] [DecidableEq X] [Nonempty Dig] {ε : ℝ} (h0 : 0 ≤ ε)
    (sound : ∀ c, (S.code c).Sound ε) [Fintype Ω] [Nonempty Ω] (q : ℕ)
    (E : Ω → Alg (X ⊕ Dig) (Dig × Γ) (Dig × Forest X)) (hq : ∀ ω, (E ω).AtMost q)
    (hask : ∀ ω O, .inr ((E ω).run O).1 ∈ (E ω).asked O ∧ ∀ x ∈ ((E ω).run O).2.inputs, .inl x ∈ (E ω).asked O) :
    pr (fun ((ω, O) : Ω × (X ⊕ Dig → Dig × Γ)) =>
      Solution S.toParse S.body S.Lucky (fun x => some (O (.inl x)).1) (fun y => some (O (.inr y)).2)
        ((E ω).run O).1 ((E ω).run O).2)
      ≤ q * ε + (f + 1) * q ^ 2 / Fintype.card Dig :=
  puzzle_ideal _ _ _ (S.lucky_le h0 sound) q E hq hask

#print axioms solution_of_unbalanced
#print axioms last_value
#print axioms balance_puzzle
#print axioms balance
#print axioms balance_ideal
end Scheme
end MaskedSum
