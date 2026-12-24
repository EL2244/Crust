import Nunatak.Engine.Proof.Slips.SignerEager
/-! # A signer's exchange with the weights fixed

With the weights read from a table, what a signer does with a body: the checks that it passed and what it then sent. And what
it reads of the coins of the other signer's proof, of the dealer's pair and tags on them, and of the weights: a step reads a
coin and its tag only to show them, and the pair, all the coins and their weights only at the test of the fifth level. -/
noncomputable section
namespace Nunatak.Engine.Slips.Signer
open Classical Function Common Nunatak.Protocol Nunatak.Engine
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
variable {F : Field₂} {M : EtaMac} {α : Type}

/-! ## The weights from a table -/
/-- A call of the engine's oracles, with the weights read from a table. -/
def subW (Wt : Wts F) : (y : Call F M) → Ask F M (Call.Reply F M y)
  | .weights x => pure (Wt x)
  | y => call y
/-- The weights as a sequence, zero past their count. -/
def wfun (w : Weights F) : ℕ → F.E := fun j => if h : j < relCap then w ⟨j, h⟩ else 0
theorem via_weightsOf (Wt : Wts F) (x : F.E) : (weightsOf (M := M) x).via (subW Wt) = pure (wfun (Wt x)) := rfl
theorem via_digests (Wt : Wts F) (I : Inputs F M) (P : Part F M) : (I.digests P).via (subW Wt) = I.digests P := by
  cases P <;> rfl
theorem via_dealerCoins (Wt : Wts F) (I : Inputs F M) (gs : Fin 6 → B64) : (I.dealerCoins gs).via (subW Wt) = I.dealerCoins gs :=
  rfl
theorem via_firstPart (Wt : Wts F) (I : Inputs F M) (P : Part F M) (st : RunState F M) :
    (I.firstPart P st).via (subW Wt) = I.firstPart P st := by
  unfold Inputs.firstPart
  rw [via_bind, via_digests]
  refine seq_congr rfl fun gs => ?_
  rw [via_bind, via_dealerCoins]
  rfl

/-! ## What a run reads of coins, pads, pairs and tags -/
/-- The dealer's pair of a signer's proof, with its tags on that proof's coins. -/
abbrev Pd (F : Field₂) := FinalPair F × (Fin 5 → F.E)
/-- A seed with the given coins and no pads. -/
def fixSeed (cn : Signer → Coins F) (v : Seed F M) : Seed F M := { v with coins := cn, padOne := 0, padTwo := fun _ _ => 0 }
/-- A seed without its coins and pads. -/
def strip (v : Seed F M) : Seed F M := fixSeed (fun _ => Classical.arbitrary _) v
/-- A run's inputs without the coins and pads of its seeds. -/
def stripI (I : Inputs F M) : Inputs F M := { I with seedD := fun s => strip (I.seedD s), seedC := fun s => strip (I.seedC s) }
/-- The coins and pads of a seed. -/
abbrev Dress (F : Field₂) (M : EtaMac) := (Signer → Coins F) × PartOne F M × (Fin 65 → Fin 65 → PartTwo F M)
/-- A seed with the given coins and pads. -/
def dressSeed (x : Dress F M) (v : Seed F M) : Seed F M := { v with coins := x.1, padOne := x.2.1, padTwo := x.2.2 }
/-- The coins and pads of a seed. -/
def dressOf (v : Seed F M) : Dress F M := (v.coins, v.padOne, v.padTwo)
/-- A run's inputs with the given coins and pads in its seeds. -/
def dress (I : Inputs F M) (x : (Sid → Dress F M) × (Sid → Dress F M)) : Inputs F M :=
  { I with seedD := fun s => dressSeed (x.1 s) (I.seedD s), seedC := fun s => dressSeed (x.2 s) (I.seedC s) }
theorem dress_strip (I : Inputs F M) :
    dress (stripI I) (fun s => dressOf (I.seedD s), fun s => dressOf (I.seedC s)) = I := rfl
/-- Two runs whose inputs differ in coins and pads alone are two dressings of one run. -/
theorem exists_dress {I I' : Inputs F M} (e : stripI I' = stripI I) : ∃ N x x', I = dress N x ∧ I' = dress N x' :=
  ⟨stripI I, _, _, (dress_strip I).symm, by rw [← e]; exact (dress_strip I').symm⟩
/-- The coins of the other signer's proof. -/
def coinsOf (I : Inputs F M) : Coins F := (I.seedD I.sid).coins I.other
/-- A part with the given pair and tags of the other signer's proof. -/
def fixPart (d : Pd F) : Part F M → Part F M
  | .inl p => .inl (p.1, d.1, d.2, p.2.2.2)
  | .inr p => .inr (p.1, p.2.1, d.1, d.2, p.2.2.2.2)
theorem fixPart_self (P : Part F M) : fixPart (Inputs.otherFromPart P) P = P := by cases P <;> rfl
theorem otherFromPart_fix (d : Pd F) (P : Part F M) : Inputs.otherFromPart (fixPart d P) = d := by cases P <;> rfl
theorem tags_fix (d : Pd F) (P : Part F M) : Part.tags F M (fixPart d P) = Part.tags F M P := by cases P <;> rfl
theorem fixPart_fix (d d' : Pd F) (P : Part F M) : fixPart d (fixPart d' P) = fixPart d P := by cases P <;> rfl

/-- The run's state with the other's body taken. -/
abbrev addBody (st : RunState F M) (b : Body F) : RunState F M := { st with theirs := st.theirs ++ [b] }
/-- The seed of the weights of the run's own proof, as it took it. -/
def firstIn (st : RunState F M) : F.E := ((Inputs.coinsIn st).getD 0 (0, 0)).1
/-- The openings whose halves the next body holds. -/
def openNext (n : ℕ) (st : RunState F M) : List ℕ :=
  (List.range n).filter fun o => (Inputs.halvesOf st true).length ≤ o ∧ o ≤ (Inputs.halvesOf st false).length
/-- The next body shows a coin of the other's proof. -/
def Shows (n : ℕ) (st : RunState F M) : Prop :=
  (Inputs.halvesOf st false).length = n ∧ (Inputs.halvesOf st true).length + (openNext n st).length = n ∧
    Inputs.coinsOut st < 5 ∧ (Inputs.coinsOut st = 0 ∨ Inputs.coinsOut st ≤ (Inputs.levelsIn st).length)
/-- The halves of the next body. -/
def halvesNext (I : Inputs F M) (P : Part F M) (st : RunState F M) : List (Opening .commit) :=
  (openNext I.total st).foldl (fun acc o => acc ++ [I.myHalf P { st with mine := st.mine ++ [⟨none, acc, none, none, none⟩] } o]) []
/-- The place of the next coin to show. -/
abbrev nextCoin (st : RunState F M) : Fin 5 := ⟨Inputs.coinsOut st % 5, Nat.mod_lt _ (by norm_num)⟩
/-- The test of the other's proof on the levels `lv`, with the weights from the table. -/
def Passes (Wt : Wts F) (I : Inputs F M) (P : Part F M) (st : RunState F M) (lv : List (LevelVals F)) : Prop :=
  let v := I.secondTables st I.other
  Check.Field.test F (Inputs.otherFromPart P).1 (Check.Field.pair₂ F v.1 v.2.1 v.2.2 (wfun (Wt (coinsOf I).1))
    (fun i => lv.getD i 0) ((I.seedC I.sid).proof I.other 0) (points (coinsOf I)))
theorem via_otherPasses (Wt : Wts F) (I : Inputs F M) (P : Part F M) (st : RunState F M) (lv : List (LevelVals F)) :
    (I.otherPasses P st lv).via (subW Wt) = pure (Passes Wt I P st lv) := rfl

/-- The coin of the next body, with its tag. -/
def coinNext (I : Inputs F M) (P : Part F M) (st : RunState F M) : Option (F.E × F.E) :=
  if (Inputs.halvesOf st false).length = I.total ∧ (Inputs.halvesOf st true).length + (openNext I.total st).length = I.total ∧
    Inputs.coinsOut st < 5 ∧ (Inputs.coinsOut st = 0 ∨ Inputs.coinsOut st ≤ (Inputs.levelsIn st).length) then
    some (shown (coinsOf I) (nextCoin st), (Inputs.otherFromPart P).2 (nextCoin st)) else none
theorem coinNext_pos {I : Inputs F M} (P : Part F M) {st : RunState F M} (s : Shows I.total st) :
    coinNext I P st = some (shown (coinsOf I) (nextCoin st), (Inputs.otherFromPart P).2 (nextCoin st)) := if_pos s
theorem coinNext_neg {I : Inputs F M} (P : Part F M) {st : RunState F M} (s : ¬ Shows I.total st) : coinNext I P st = none :=
  if_neg s
/-- The last part of the next body: its end, once both proofs are through. -/
def finish (I : Inputs F M) (st : RunState F M) (gs : Fin 6 → B64) (b : Body F) : Ask F M (Body F) :=
  if ¬ (st.mine.filterMap (·.fin)).length > 0 ∧ (Inputs.levelsIn st).length = 5 ∧ st.theirs ≠ [] ∧
      Inputs.levelsOut st + (if b.level.isSome then 1 else 0) = 5 then do
    let T := I.transcript gs st.mine st.theirs
    pure { b with fin := some (← ask' (.mac (I.seedC I.sid).exchangeMac (.fin I.me (T.1, T.2 ++ [b])))) }
  else pure b
theorem nextBody_eq (I : Inputs F M) (P : Part F M) (st : RunState F M) : I.nextBody P st = (do
    let gs ← I.digests P
    let first ← (if st.mine = [] then some <$> I.firstPart P st else pure none)
    let level ← (if Inputs.levelsOut st < 5 ∧ Inputs.levelsOut st + 1 ≤ (Inputs.coinsIn st).length then
      some <$> I.myLevel P { st with mine := st.mine ++ [⟨none, halvesNext I P st, none, none, none⟩] }
        ⟨Inputs.levelsOut st % 5, Nat.mod_lt _ (by norm_num)⟩ else pure none)
    finish I st gs ⟨first, halvesNext I P st, coinNext I P st, level, none⟩) := rfl
theorem via_finish (Wt : Wts F) (I : Inputs F M) (st : RunState F M) (gs : Fin 6 → B64) (b : Body F) :
    (finish I st gs b).via (subW Wt) = finish I st gs b := by
  unfold finish; split_ifs <;> rfl

section Same
variable (N : Inputs F M) (P : Part F M) (st : RunState F M) (q : Option (Part F M)) (x x' : (Sid → Dress F M) × (Sid → Dress F M)) (d d' : Pd F)
  (Wt Wt' : Wts F)
theorem accepts_norm (b : Body F)
    (h : b.level.isSome → (Inputs.levelsIn st).length = 4 → 
      coinsOf (dress N x') = coinsOf (dress N x) ∧ d'.1 = d.1 ∧ Wt' (coinsOf (dress N x)).1 = Wt (coinsOf (dress N x)).1) :
    ((dress N x').accepts (fixPart d' P) { st with part := q } b).via (subW Wt') =
      ((dress N x).accepts (fixPart d P) st b).via (subW Wt) := by
  unfold Inputs.accepts
  rw [via_bind, via_bind, via_digests, via_digests]
  refine seq_congr (by cases P <;> rfl) fun gs => ?_
  rw [via_bind, via_bind, via_firstPart, via_firstPart]
  refine seq_congr (by cases P <;> rfl) fun first => ?_
  obtain ⟨f, hs, co, lv, fi⟩ := b
  rcases lv with _ | lv
  · cases fi <;> rfl
  · dsimp only
    rw [via_bind, via_bind]
    refine seq_congr ?_ fun pass => by cases fi <;> rfl
    by_cases j : (Inputs.levelsIn st).length = 4
    · obtain ⟨ec, e, w⟩ := h rfl j
      rw [if_pos j, if_pos (by exact j), via_otherPasses, via_otherPasses]
      unfold Passes
      rw [otherFromPart_fix, otherFromPart_fix, e, ec, w]
      rfl
    · rw [if_neg j, if_neg (by exact j)]; rfl
theorem nextBody_norm (h₁ : Shows N.total st → 
      shown (coinsOf (dress N x')) (nextCoin st) = shown (coinsOf (dress N x)) (nextCoin st) ∧ d'.2 (nextCoin st) = d.2 (nextCoin st))
    (h₂ : Inputs.coinsIn st ≠ [] → Wt' (firstIn st) = Wt (firstIn st)) :
    ((dress N x').nextBody (fixPart d' P) { st with part := q }).via (subW Wt') =
      ((dress N x).nextBody (fixPart d P) st).via (subW Wt) := by
  rw [nextBody_eq, nextBody_eq, via_bind, via_bind, via_digests, via_digests]
  refine seq_congr (by cases P <;> rfl) fun gs => ?_
  rw [via_bind, via_bind]
  refine seq_congr ?_ fun first => ?_
  · rw [via_ite, via_ite, via_map, via_map, via_firstPart, via_firstPart]
    cases P <;> rfl
  rw [via_bind, via_bind]
  refine seq_congr ?_ fun level => ?_
  · by_cases k : Inputs.levelsOut st < 5 ∧ Inputs.levelsOut st + 1 ≤ (Inputs.coinsIn st).length
    · rw [if_pos k, if_pos (by exact k), via_map, via_map]
      have w := h₂ (by intro e; rw [e] at k; exact absurd k.2 (by simp))
      unfold Inputs.myLevel
      rw [via_bind, via_bind, via_weightsOf, via_weightsOf]
      refine congrArg _ (seq_congr (congrArg (fun x => pure (wfun x)) w) fun _ => ?_)
      cases P <;> rfl
    · rw [if_neg k, if_neg (by exact k)]; rfl
  · have e : coinNext (dress N x') (fixPart d' P) { st with part := q } = coinNext (dress N x) (fixPart d P) st := by
      by_cases s : Shows N.total st
      · rw [coinNext_pos _ (by exact s), coinNext_pos _ (by exact s), otherFromPart_fix, otherFromPart_fix]
        exact congrArg some (Prod.ext (h₁ s).1 (h₁ s).2)
      · rw [coinNext_neg _ (by exact s), coinNext_neg _ (by exact s)]
    rw [via_finish, via_finish, e]
    cases P <;> rfl
theorem send_norm (h₁ : Shows N.total st → 
      shown (coinsOf (dress N x')) (nextCoin st) = shown (coinsOf (dress N x)) (nextCoin st) ∧ d'.2 (nextCoin st) = d.2 (nextCoin st))
    (h₂ : Inputs.coinsIn st ≠ [] → Wt' (firstIn st) = Wt (firstIn st)) :
    ((dress N x').send (fixPart d' P) { st with part := q }).via (subW Wt') =
      (fun r => (r.1, { r.2 with part := q })) <$> ((dress N x).send (fixPart d P) st).via (subW Wt) := by
  unfold Inputs.send
  rw [via_bind, via_bind, map_bind]
  exact seq_congr (nextBody_norm N P st q x x' d d' Wt Wt' h₁ h₂) fun _ => rfl
theorem take_norm (b : Body F)
    (h : b.level.isSome → (Inputs.levelsIn st).length = 4 → 
      coinsOf (dress N x') = coinsOf (dress N x) ∧ d'.1 = d.1 ∧ Wt' (coinsOf (dress N x)).1 = Wt (coinsOf (dress N x)).1)
    (h₁ : Shows N.total (addBody st b) → 
      shown (coinsOf (dress N x')) (nextCoin st) = shown (coinsOf (dress N x)) (nextCoin st) ∧ d'.2 (nextCoin st) = d.2 (nextCoin st))
    (h₂ : Wt' (firstIn (addBody st b)) = Wt (firstIn (addBody st b))) :
    ((dress N x').take (fixPart d' P) { st with part := q } b).via (subW Wt') =
      (fun r => (r.1, { r.2 with part := q })) <$> ((dress N x).take (fixPart d P) st b).via (subW Wt) := by
  unfold Inputs.take
  rw [via_bind, via_bind, map_bind]
  refine seq_congr (accepts_norm N P st q x x' d d' Wt Wt' b h) fun ok => ?_
  by_cases k : ok
  · rw [if_pos k, if_pos k]
    dsimp only
    by_cases e : st.mine.filterMap (·.fin) ≠ []
    · rw [if_pos e, if_pos e]; rfl
    · rw [if_neg e, if_neg e, via_bind, via_bind, map_bind,
        send_norm N P (addBody st b) q x x' d d' Wt Wt' h₁ (fun _ => h₂), bind_map_left]
      refine seq_congr rfl fun ⟨out, st'⟩ => ?_
      by_cases k' : out = ⟨none, [], none, none, none⟩ ∧ ¬ st'.delivered
      · dsimp only
        rw [if_pos k', if_pos (by exact k')]; rfl
      · dsimp only
        rw [if_neg k', if_neg (by exact k')]; rfl
  · rw [if_neg k, if_neg k]; rfl
end Same

/-- **A body taken, under other coins.** Two runs whose inputs differ in coins and pads alone, and whose parts differ in the
dealer's pair and tags alone, take a body alike, if they agree on what the step reads. -/
theorem take_same {I I' : Inputs F M} (e : stripI I' = stripI I) (P : Part F M) (d' : Pd F) (st : RunState F M)
    (q : Option (Part F M)) (Wt Wt' : Wts F) (b : Body F)
    (h : b.level.isSome → (Inputs.levelsIn st).length = 4 →
      coinsOf I' = coinsOf I ∧ d'.1 = (Inputs.otherFromPart P).1 ∧ Wt' (coinsOf I).1 = Wt (coinsOf I).1)
    (h₁ : Shows I.total (addBody st b) → shown (coinsOf I') (nextCoin st) = shown (coinsOf I) (nextCoin st) ∧
      d'.2 (nextCoin st) = (Inputs.otherFromPart P).2 (nextCoin st))
    (h₂ : Wt' (firstIn (addBody st b)) = Wt (firstIn (addBody st b))) :
    (I'.take (fixPart d' P) { st with part := q } b).via (subW Wt') =
      (fun r => (r.1, { r.2 with part := q })) <$> (I.take P st b).via (subW Wt) := by
  obtain ⟨N, x, x', rfl, rfl⟩ := exists_dress e
  have := take_norm N P st q x x' _ _ Wt Wt' b h h₁ h₂
  rwa [fixPart_self] at this
theorem total_pos (I : Inputs F M) : 0 < I.total := by unfold Inputs.total; omega
/-- The first body, under other coins. -/
theorem send_same {I I' : Inputs F M} (e : stripI I' = stripI I) (P : Part F M) (d' : Pd F) (st : RunState F M)
    (q : Option (Part F M)) (Wt Wt' : Wts F) (h : st.theirs = []) :
    (I'.send (fixPart d' P) { st with part := q }).via (subW Wt') =
      (fun r => (r.1, { r.2 with part := q })) <$> (I.send P st).via (subW Wt) := by
  obtain ⟨N, x, x', rfl, rfl⟩ := exists_dress e
  have := send_norm N P st q x x' (Inputs.otherFromPart P) d' Wt Wt' (fun s => ?_) fun s => ?_
  · rwa [fixPart_self] at this
  · have := s.1
    simp only [Inputs.halvesOf, h] at this
    exact absurd this (total_pos N).ne
  · simp [Inputs.coinsIn, h] at s

/-! ## What a step leaves -/
/-- The run has sent its end. -/
def Ended (st : RunState F M) : Prop := st.mine.filterMap (·.fin) ≠ []
theorem length_halvesNext (I : Inputs F M) (P : Part F M) (st : RunState F M) :
    (halvesNext I P st).length = (openNext I.total st).length := by
  have key : ∀ (l : List ℕ) (f : List (Opening .commit) → ℕ → Opening .commit) (acc : List (Opening .commit)),
      (l.foldl (fun acc o => acc ++ [f acc o]) acc).length = acc.length + l.length := fun l f => by
    induction l with
    | nil => simp
    | cons o l ih => intro acc; simp only [List.foldl_cons, ih, List.length_append, List.length_cons, List.length_nil]; omega
  exact (key _ _ []).trans (Nat.zero_add _)
theorem nextBody_leaves (I : Inputs F M) (P : Part F M) (st : RunState F M) :
    Leaves (fun o => o.halves = halvesNext I P st ∧ o.coin = coinNext I P st ∧ (o.fin.isSome → (Inputs.levelsIn st).length = 5))
      (I.nextBody P st) := by
  rw [nextBody_eq]
  refine lv_seq _ fun gs => lv_seq _ fun first => lv_seq _ fun level => ?_
  unfold finish
  refine lv_ite (fun k => lv_seq _ fun t => lv_pure ?_) fun _ => lv_pure ?_
  · exact ⟨rfl, rfl, fun _ => k.2.1⟩
  · exact ⟨rfl, rfl, fun e => by simp at e⟩
/-- What holds after the run took the body `b`. -/
structure Took (Wt : Wts F) (I : Inputs F M) (P : Part F M) (st : RunState F M) (b : Body F) (st' : RunState F M) : Prop where
  theirs : st'.theirs = st.theirs ++ [b]
  part : st'.part = st.part
  halves : Inputs.halvesOf st' true = Inputs.halvesOf st true ++ if Ended st then [] else halvesNext I P (addBody st b)
  coins : Inputs.coinsOut st' = Inputs.coinsOut st + if ¬ Ended st ∧ Shows I.total (addBody st b) then 1 else 0
  fin : Ended st' → Ended st ∨ (Inputs.levelsIn (addBody st b)).length = 5
  room : (Inputs.halvesOf st false).length + b.halves.length ≤ I.total
  level : ∀ lv ∈ b.level, (Inputs.levelsIn st).length < 5 ∧ (Inputs.levelsIn st).length + 1 ≤ Inputs.coinsOut st ∧
    ((Inputs.levelsIn st).length = 4 → Passes Wt I P st (Inputs.levelsIn st ++ [lv]))
theorem accepts_leaves (Wt : Wts F) (I : Inputs F M) (P : Part F M) (st : RunState F M) (b : Body F) :
    Leaves (fun ok : Prop => ok → (Inputs.halvesOf st false).length + b.halves.length ≤ I.total ∧
      ∀ lv ∈ b.level, (Inputs.levelsIn st).length < 5 ∧ (Inputs.levelsIn st).length + 1 ≤ Inputs.coinsOut st ∧
        ((Inputs.levelsIn st).length = 4 → Passes Wt I P st (Inputs.levelsIn st ++ [lv]))) ((I.accepts P st b).via (subW Wt)) := by
  unfold Inputs.accepts
  rw [via_bind]
  refine lv_seq _ fun gs => ?_
  rw [via_bind]
  refine lv_seq _ fun first => ?_
  obtain ⟨f, hs, co, lv, fi⟩ := b
  rcases lv with _ | lv
  · cases fi
    · exact lv_pure fun ok => ⟨ok.2.2.1, fun _ e => by simp at e⟩
    · exact fun t ok => ⟨ok.2.2.1, fun _ e => by simp at e⟩
  · dsimp only
    rw [via_bind]
    refine lv_bind (P := fun pass : Prop => pass → (Inputs.levelsIn st).length = 4 → Passes Wt I P st (Inputs.levelsIn st ++ [lv]))
      ?_ fun pass hp => ?_
    · by_cases j : (Inputs.levelsIn st).length = 4
      · rw [if_pos j, via_otherPasses]; exact lv_pure fun k _ => k
      · rw [if_neg j]; exact lv_pure fun _ k => absurd k j
    · cases fi
      · exact lv_pure fun ok => ⟨ok.2.2.1, fun _ e => by
          obtain rfl := Option.some.inj e; exact ⟨ok.2.2.2.2.1.1, ok.2.2.2.2.1.2.1, hp ok.2.2.2.2.1.2.2⟩⟩
      · exact fun t ok => ⟨ok.2.2.1, fun _ e => by
          obtain rfl := Option.some.inj e; exact ⟨ok.2.2.2.2.1.1, ok.2.2.2.2.1.2.1, hp ok.2.2.2.2.1.2.2⟩⟩
theorem isSome_coinNext (I : Inputs F M) (P : Part F M) (st : RunState F M) : (coinNext I P st).isSome ↔ Shows I.total st := by
  by_cases s : Shows I.total st
  · simp [coinNext_pos P s, s]
  · simp [coinNext_neg P s, s]
theorem take_leaves (Wt : Wts F) (I : Inputs F M) (P : Part F M) (st : RunState F M) (b : Body F) :
    Leaves (fun r => r.2 = { st with failed := true } ∨ Took Wt I P st b r.2) ((I.take P st b).via (subW Wt)) := by
  unfold Inputs.take
  rw [via_bind]
  refine lv_bind (accepts_leaves Wt I P st b) fun ok hk => ?_
  by_cases k : ok
  · rw [if_pos k]
    obtain ⟨room, level⟩ := hk k
    dsimp only
    by_cases e : st.mine.filterMap (·.fin) ≠ []
    · rw [if_pos e]
      exact lv_pure (.inr ⟨rfl, rfl, by rw [if_pos (by exact e), List.append_nil]; rfl,
        by rw [if_neg fun h => h.1 e]; rfl, fun _ => .inl e, room, level⟩)
    · rw [if_neg e]
      refine lv_via ?_ _
      unfold Inputs.send
      rw [bind_assoc]
      refine lv_bind (nextBody_leaves I P (addBody st b)) fun o ⟨oh, oc, of⟩ => ?_
      rw [pure_bind]
      dsimp only
      have sc := isSome_coinNext I P (addBody st b)
      split_ifs with k'
      · obtain ⟨rfl, -⟩ := k'
        refine lv_pure (.inr ⟨rfl, rfl, ?_, ?_, fun h => .inl h, room, level⟩)
        · rw [if_neg (by exact e), ← oh, List.append_nil]; rfl
        · rw [← oc] at sc
          rw [if_neg fun h => by simpa using sc.2 h.2]; rfl
      · refine lv_pure (.inr ⟨rfl, rfl, ?_, ?_, fun h => ?_, room, level⟩)
        · rw [if_neg (by exact e), ← oh]; simp [Inputs.halvesOf]
        · rw [← oc] at sc
          by_cases s : Shows I.total (addBody st b)
          · rw [if_pos ⟨e, s⟩]
            obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (sc.2 s)
            simp [Inputs.coinsOut, hx]
          · rw [if_neg fun h => s h.2]
            have hx : o.coin = none := by simpa using fun h => s (sc.1 h)
            simp [Inputs.coinsOut, hx]
        · refine .inr (of ?_)
          rcases hf : o.fin with _ | t
          · exact absurd (by simpa [Ended, hf] using h) e
          · rfl
  · rw [if_neg k]; exact lv_pure (.inl rfl)
/-- The first body shows no coin and holds no end. -/
theorem send_leaves (I : Inputs F M) (P : Part F M) (st : RunState F M) (h : st.theirs = []) (h' : st.mine = []) :
    Leaves (fun r => r.2.theirs = [] ∧ r.2.part = st.part ∧ r.2.failed = st.failed ∧ Inputs.coinsOut r.2 = 0 ∧ ¬ Ended r.2)
      (I.send P st) := by
  unfold Inputs.send
  refine lv_bind (nextBody_leaves I P st) fun o ⟨_, oc, of⟩ => lv_pure ⟨h, rfl, rfl, ?_, ?_⟩
  · have s : ¬ Shows I.total st := fun s => by
      have := s.1
      simp only [Inputs.halvesOf, h] at this
      exact absurd this (total_pos I).ne
    have hx : o.coin = none := by rw [oc, coinNext_neg P s]
    simp [Inputs.coinsOut, h', hx]
  · have hx : o.fin = none := by
      rcases hf : o.fin with _ | t
      · rfl
      · simpa [Inputs.levelsIn, h] using of (by simp [hf])
    simp [Ended, h', hx]
end Nunatak.Engine.Slips.Signer
