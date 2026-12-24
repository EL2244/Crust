import MoulinMajority.Sealed.Adaptive.OnBytes.Proof.SealsBase
/-! # The hosts between real and ideal seals

`toRedraw` draws the tags that nobody has read at a first close, and has the stream and the hashes under them set anew.
`soft b` keeps these values in private cells. Calls meet them at once if b holds, and else only after the tags have left or an end has fallen. -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Seal
open Classical Function Common Common.Hop MoulinMajority.Linking.Guess
open Moulin.Proof.Box (Ora)
open scoped ENNReal
variable {G : Setup} {α : Type}

/-- The parties that have fallen so far. -/
abbrev now (s : Mid G) : Bad := Bad.of s.vault.fallen.toFinset
abbrev gone (s : Mid G) : Finset (Party G) := @Setup.corrupt (now s) G
abbrev Whole (s : Mid G) := @Mid.Whole G s (now s)
theorem mem_gone {s : Mid G} {j : Party G} : j ∈ gone s ↔ j ∈ s.vault.fallen := by
  simp only [Setup.corrupt, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨k, hk, e⟩ => Fin.ext e ▸ List.mem_toFinset.1 hk, fun h => ⟨j, List.mem_toFinset.2 h, rfl⟩⟩
/-- The calls that touch no seal and no tag under one. -/
def flat : Svc G → Bool
  | .ask _ | .want _ (.pub _) | .want _ (.close ..) | .want _ (.due ..) | .want _ (.expects ..) => false
  | _ => true
/-- The cells that these calls read. -/
def Plain : Cell G ⊕ Ora → Prop
  | .inl (.mark ..) | .inl (.cover ..) | .inl (.markHash ..) | .inl (.base (.cover ..)) | .inl (.base (.markHash ..)) => False
  | _ => True
/-- The standing parties among S whose tags for i on v have not left. -/
def news (s : Mid G) (l : Label) (v : Dig) (S : Finset (Party G)) (i : Party G) : List (Party G) :=
  (others S i).filter fun j => j ∉ gone s ∧ ¬ s.Gave l v j
/-- The state after the first close of party i. -/
def formedBy (s : Mid G) (l : Label) (v : Dig) (S : Finset (Party G)) (i : Party G) (held : List ((Label × Dig × Party G) × Mark × Stream)) : Mid G :=
  { s with formed := ((l, v, i), S) :: s.formed, fresh := (news s l v S i).map (v, ·, i) ++ s.fresh, held := held ++ s.held }

/-! ## Values set anew -/
inductive Pt (G : Setup) | cover (l : Label) (y : Mark) (v : Dig) (i : Party G) | hash (v : Dig) (j i : Party G) (y : Mark)
abbrev Picks (G : Setup) := Label × Party G × Party G × Dig → Option Mark
abbrev Boxed (G : Setup) := Redraw.Call (Pt G) (Party G → Mark)
abbrev Code (G : Setup) := Prog (Boxed G ⊕ Cell G ⊕ Ora) (Two (Redraw.Call.Reply Stream) (Below G))
def low (p : Low G α) : Code G α := p.via fun z => .ask (.inr z) .ret
def spot (x : Pt G) : Code G Stream := .ask (.inl (.ask x)) .ret
def markAt (s : Mid G) (d : Picks G) (l : Label) (j i : Party G) (v : Dig) : Code G Mark := (d (l, j, i, v)).elim (low (s.mark l j i v)) pure
def cellAt (s : Mid G) (d : Picks G) : (c : Cell G) → Code G c.Ans
  | .mark l j i v => markAt s d l j i v
  | c => low (look c)
def restAt : (x : Point G) → Code G x.Ans
  | .cover l y v i => spot (.cover l y v i)
  | .markHash v j i y => head <$> spot (.hash v j i y)
  | x => low (look (.base x))
def askAt (s : Mid G) (d : Picks G) : (x : Point G) → Code G x.Ans := s.vault.ask (cellAt s d) restAt
/-- The expected tags: new ones from a, and the others as read. -/
def dueOf (all new : List (Party G)) (olds : List Mark) (a : Party G → Mark) : List Mark := List.zipWith (fun j o => if j ∈ new then a j else o) all olds
def points (l : Label) (v : Dig) (i : Party G) (all new : List (Party G)) (olds : List Mark) (a : Party G → Mark) : List (Pt G) :=
  .cover l (total (dueOf all new olds a)) v i :: new.map fun j => .hash v j i (a j)
def drawnBy (d : Picks G) (l : Label) (v : Dig) (i : Party G) (new : List (Party G)) (a : Party G → Mark) : Picks G :=
  fun k => if k.1 = l ∧ k.2.1 ∈ new ∧ k.2.2 = (i, v) then some (a k.2.1) else d k
def dueAt (s : Mid G) (d : Picks G) (i : Party G) (l : Label) (v : Dig) (S : Finset (Party G)) : Code G (List Mark × Picks G) :=
  let new := news s l v S i
  if s.Gave l v i ∨ new = [] then (·, d) <$> (others S i).mapM fun j => markAt s d l j i v else do
    let olds ← (others S i).mapM fun j => if j ∈ new then pure 0 else markAt s d l j i v
    let r ← .ask (.inl (.set ((unif (Party G → Mark)).map fun a => (points l v i (others S i) new olds a, a)))) .ret
    let a ← Option.elim r (sample (unif (Party G → Mark))) (pure ·.2)
    pure (dueOf (others S i) new olds a, drawnBy d l v i new a)
def closeAt (s : Mid G) (d : Picks G) (i : Party G) (l : Label) (v : Dig) (S : Finset (Party G)) (last : Bool) (m : Bytes) :
    Code G (Closed × Mid G × Picks G) := do
  let give ← (others S i).mapM fun j => markAt s d l i j v
  let due ← dueAt s d i l v S
  let hashes ← if last then ((others S i).zip due.1).mapM fun y => head <$> spot (.hash v y.1 i y.2) else pure []
  let pad ← spot (.cover l (total due.1) v i)
  pure ((give, hashes, under pad (List.replicate 48 0 ++ m)), if s.Gave l v i then s else formedBy s l v S i [], due.2)
def redrawing : (x : Svc G) → Mid G × Picks G → Code G (x.Ans × Mid G × Picks G)
  | .ask x, s => (·, s) <$> askAt s.1 s.2 x
  | .want i (.pub x), s => if i ∈ gone s.1 then pure ((Want.pub x).junk, s) else (·, s) <$> askAt s.1 s.2 x
  | .want i (.close l v S last m), s => if i ∈ gone s.1 ∨ ¬ s.1.Agrees l v S then pure (([], [], []), s) else closeAt s.1 s.2 i l v S last m
  | .want i (.due v S y), s => if i ∈ gone s.1 ∨ s.1.formed.lookup (.view, v, i) ≠ some S then pure (false, s) else
      (fun l => (decide (y = total l), s)) <$> (others S i).mapM fun j => markAt s.1 s.2 .view j i v
  | .want i (.expects v j y), s => if i ∈ gone s.1 ∨ ¬ (∃ S ∈ s.1.formed.lookup (.view, v, i), j ∈ S.erase i) then pure (false, s) else
      (fun w => (decide (y = w), s)) <$> markAt s.1 s.2 .view j i v
  | x, s => (fun r => (r.1, r.2, s.2)) <$> low (mid true false x s.1)
def toRedraw (G : Setup) : Common.Layer Unit (Svc.Ans (G := G)) Bool Unit (Redraw.Call.Reply (X := Pt G) (S := Party G → Mark) Stream) Bool where
  σ := Mid G × Picks G
  Z := Cell G ⊕ Ora
  V := Below G
  ν := belowLaw G
  first _ := .draw (unif (Keys G)) fun K => .ret ((), { vault := { keys := K } }, fun _ => none)
  host := redrawing
  last b s := pure (b && decide s.1.Apart)

/-! ## Values in private cells -/
/-- The points of the oracles, as the adversary and as party i call them, and the tests of a sum and of one tag. -/
inductive Spot (G : Setup)
  | point (x : Point G) | pub (i : Party G) (x : Point G) | ora (z : Ora)
  | due (i : Party G) (v : Dig) (S : Finset (Party G)) (y : Mark) | expects (i : Party G) (v : Dig) (j : Party G) (y : Mark)
abbrev Spot.Ans : Spot G → Type | point x | pub _ x => x.Ans | ora z => z.Ans | _ => Bool
def sumAt (s : Mid G) (l : Label) (v : Dig) (S : Finset (Party G)) (i : Party G) : Low G Mark := total <$> (others S i).mapM fun j => s.mark l j i v
def glance (b : Bool) (s : Mid G) : (x : Point G) → Low G x.Ans
  | .cover l y v i => match s.held.lookup (l, v, i), s.formed.lookup (l, v, i) with
    | some z, some S => if b ∨ i ∈ gone s ∨ Whole s l v S then do if y = (← sumAt s l v S i) then pure z.2 else look (.base (.cover l y v i))
      else look (.base (.cover l y v i))
    | _, _ => look (.base (.cover l y v i))
  | .markHash v j i y => match s.formed.find? fun z => z.1.2 = (v, i) with
    | some z => if (v, j, i) ∈ s.fresh ∧ (b ∨ s.Gave z.1.1 v j ∨ j ∈ gone s ∨ i ∈ gone s) then do
        if y = (← s.mark z.1.1 j i v) then look (.markHash v j i) else look (.base (.markHash v j i y))
      else look (.base (.markHash v j i y))
    | none => look (.base (.markHash v j i y))
  | x => look (.base x)
def peek (b : Bool) (s : Mid G) : (p : Spot G) → Low G p.Ans
  | .point x => s.vault.ask look (glance b s) x
  | .pub i x => if i ∈ gone s then pure (Want.pub x).junk else s.vault.ask look (glance b s) x
  | .ora z => .ask (.inr z) .ret
  | .due i v S y => if i ∈ gone s ∨ s.formed.lookup (.view, v, i) ≠ some S ∨ ¬ b ∧ ¬ Whole s .view v (S.erase i) then pure false else
      (fun w => decide (y = w)) <$> sumAt s .view v S i
  | .expects i v j y => if i ∈ gone s ∨ ¬ (∃ S ∈ s.formed.lookup (.view, v, i), j ∈ S.erase i) ∨ ¬ b ∧ j ∉ gone s ∧ ¬ s.Gave .view v j then pure false
      else (fun w => decide (y = w)) <$> s.mark .view j i v
/-- A close that reads no tag before it has left. -/
def softClose (s : Mid G) (i : Party G) (l : Label) (v : Dig) (S : Finset (Party G)) (last : Bool) (m : Bytes) : Low G (Closed × Mid G) := do
  let give ← (others S i).mapM fun j => s.mark l i j v
  let m := List.replicate 48 0 ++ m
  let s ← if s.Gave l v i then pure s else formedBy s l v S i <$>
    (if news s l v S i ≠ [] then (fun c => [((l, v, i), 0, shifted c m)]) <$> look (.cover l v i) else pure [])
  let hashes ← if last then (others S i).mapM fun j =>
      if (v, j, i) ∈ s.fresh then look (.markHash v j i) else do look (.base (.markHash v j i (← s.mark l j i v))) else pure []
  let pad ← (s.held.lookup (l, v, i)).elim (do look (.base (.cover l (← sumAt s l v S i) v i))) (pure ·.2)
  pure ((give, hashes, under pad m), s)
def soft (b : Bool) : (x : Svc G) → Mid G → Low G (x.Ans × Mid G)
  | .ask x, s => (·, s) <$> peek b s (.point x)
  | .want i (.pub x), s => (·, s) <$> peek b s (.pub i x)
  | .want i (.close l v S last m), s => if i ∈ gone s ∨ ¬ s.Agrees l v S then pure (([], [], []), s) else softClose s i l v S last m
  | .want i (.due v S y), s => (·, s) <$> peek b s (.due i v S y)
  | .want i (.expects v j y), s => (·, s) <$> peek b s (.expects i v j y)
  | x, s => mid true true x s
def softened (G : Setup) (b : Bool) : Game Unit (Svc.Ans (G := G)) Bool :=
  .on (belowLaw G) (.draw (unif (Keys G)) fun K => .ret ((), { vault := { keys := K } })) (soft b) fun a s => pure (a && decide s.Apart)
/-- The point lies under a tag between standing parties that has not left. -/
def covered (s : Mid G) : Point G → Low G Bool
  | .cover l y v i => match s.held.lookup (l, v, i), s.formed.lookup (l, v, i) with
    | some _, some S => if i ∈ gone s ∨ Whole s l v S then pure false else (fun w => decide (y = w)) <$> sumAt s l v S i
    | _, _ => pure false
  | .markHash v j i y => match s.formed.find? fun z => z.1.2 = (v, i) with
    | some z => if (v, j, i) ∈ s.fresh ∧ ¬ (s.Gave z.1.1 v j ∨ j ∈ gone s ∨ i ∈ gone s) then (fun w => decide (y = w)) <$> s.mark z.1.1 j i v else pure false
    | none => pure false
  | _ => pure false
def struck (s : Mid G) : Spot G → Low G Bool
  | .point x | .pub _ x => covered s x
  | .due i v S y => if i ∉ gone s ∧ s.formed.lookup (.view, v, i) = some S ∧ ¬ Whole s .view v (S.erase i) then
      (fun w => decide (y = w)) <$> sumAt s .view v S i else pure false
  | .expects i v j y => if i ∉ gone s ∧ (∃ S ∈ s.formed.lookup (.view, v, i), j ∈ S.erase i) ∧ j ∉ gone s ∧ ¬ s.Gave .view v j then
      (fun w => decide (y = w)) <$> s.mark .view j i v else pure false
  | .ora _ => pure false
def hider (G : Setup) : Hide.Host (Svc.Ans (G := G)) (Spot.Ans (G := G)) (Below G) where
  σ := Mid G
  ν := belowLaw G
  start := .draw (unif (Keys G)) fun K => .ret { vault := { keys := K } }
  send := soft false
  read := peek
  hit := struck
/-- What closes and falls keep true: one hash has one label and one set, and a tag of a standing party has left or is counted as new. -/
structure Kept (s : Mid G) : Prop where
  agree : ∀ y ∈ s.formed, s.Agrees y.1.1 y.1.2.1 y.2
  fresh : ∀ v j i, (v, j, i) ∈ s.fresh → ∃ l S, s.formed.lookup (l, v, i) = some S ∧ j ∈ others S i ∧ (s.held.lookup (l, v, i)).isSome
  old : ∀ l v i S, s.formed.lookup (l, v, i) = some S → ∀ j ∈ others S i, j ∉ gone s → s.Gave l v j ∨ (v, j, i) ∈ s.fresh
  held : ∀ l v i, (s.held.lookup (l, v, i)).isSome → s.Gave l v i

/-! ## Calls under shown keys -/
/-- Such a call reads a plain cell, a tag with a fallen end, or the rest. -/
theorem ask_rel (m m' : Type → Type 1) (s : Mid G) (R : (α : Type) → m α → m' α → Prop) {rd rd' rest rest'} (x : Point G)
    (plain : ∀ c, Plain (.inl c) → R _ (rd c) (rd' c)) (mark : ∀ l a b v, a ∈ gone s ∨ b ∈ gone s → R _ (rd (.mark l a b v)) (rd' (.mark l a b v)))
    (base : R _ (rest x) (rest' x)) : R _ (s.vault.ask rd rest x) (s.vault.ask rd' rest' x) := by
  cases x with
  | keyed y u =>
    simp only [Vault.ask]
    split_ifs with c
    swap; · exact base
    cases u with
    | mark l a b v =>
      refine mark l a b v ?_
      rcases le_total a b with e | e
      · simpa [Opened, Keyed.pair, Sessions.pairOf, e, mem_gone] using c.2.1
      · simpa [Opened, Keyed.pair, Sessions.pairOf, e, mem_gone, or_comm] using c.2.1
    | run rid p => exact plain (.key rid p) trivial
    | echo a b v e => exact plain (.echo a b v e) trivial
  | draw h u => simp only [Vault.ask]; cases s.vault.fallen.find? _; exacts [base, plain (.drawn ..) trivial]
  | nonce y i n =>
    simp only [Vault.ask]; cases s.vault.draws.find? _
    · exact base
    · simp only [Option.elim_some]; split_ifs; exacts [plain (.nonce ..) trivial, plain (.beside _ _ (.nonce y i n)) trivial]
  | secret y i n =>
    simp only [Vault.ask]; cases s.vault.draws.find? _
    · exact base
    · simp only [Option.elim_some]; split_ifs; exacts [plain (.secret ..) trivial, plain (.beside _ _ (.secret y i n)) trivial]
  | seeds y th i =>
    simp only [Vault.ask]; cases s.vault.draws.find? _
    · exact base
    · simp only [Option.elim_some]; split_ifs; exacts [plain (.seeds ..) trivial, plain (.beside _ _ (.seeds y th i)) trivial]
  | _ => exact base
theorem ask_all (m : Type → Type 1) (s : Mid G) (R : (α : Type) → m α → Prop) {rd rest} (x : Point G)
    (plain : ∀ c, Plain (.inl c) → R _ (rd c)) (mark : ∀ l a b v, a ∈ gone s ∨ b ∈ gone s → R _ (rd (.mark l a b v)))
    (base : R _ (rest x)) : R _ (s.vault.ask rd rest x) :=
  ask_rel m m s (fun α p _ => R α p) (rd' := rd) (rest' := rest) x plain mark base
theorem cellAt_plain {s : Mid G} {d c} (h : Plain (.inl c)) : cellAt s d c = low (look c) := by cases c <;> first | rfl | cases h
/-- A standing party is refused seeds alone. -/
theorem mid_want (g b : Bool) (s : Mid G) (i : Party G) {x : Want G} (h : flat (.want i x) = false) :
    mid g b (.want i x) s = if i ∈ gone s then pure (x.junk, s) else @Mid.want G s (now s) g b i x :=
  if_congr ⟨fun u => u.elim mem_gone.2 fun ⟨_, _, e, _⟩ => (by subst e; cases h), fun u => .inl (mem_gone.1 u)⟩ rfl rfl

/-! ## Calls that touch no seal -/
theorem only_mapM {A Z : Type} {V : Z → Type} {P : Z → Prop} {f : A → Prog Z V α} {l : List A} (h : ∀ j ∈ l, Only P (f j)) : Only P (l.mapM f) := by
  induction l with
  | nil => trivial
  | cons j l ih => rw [List.mapM_cons]; exact (h j (.head _)).bind fun _ => (ih fun j m => h j (.tail _ m)).bind fun _ => trivial
theorem flat_only {x : Svc G} (h : flat x) (g i : Bool) (s : Mid G) : Only Plain (mid g i x s) := by
  rcases x with z | x | z | j | ⟨j, x⟩
  · exact ⟨trivial, fun _ => trivial⟩
  · cases h
  · exact ⟨trivial, fun _ => trivial⟩
  · simp only [mid]; split_ifs
    · trivial
    · exact Only.map _ (Only.bind (only_mapM fun _ _ => ⟨trivial, fun _ => ⟨trivial, fun _ => trivial⟩⟩) fun _ => trivial)
  simp only [mid]; split_ifs
  · trivial
  cases x with
  | check => simp only [Mid.want]; split_ifs; exacts [⟨trivial, fun _ => trivial⟩, trivial]
  | pub | close | due | expects => cases h
  | _ => exact ⟨trivial, fun _ => trivial⟩
/-- The fallen parties after a call. -/
def after (x : Svc G) (s : Mid G) : List (Party G) := match x with
  | .fall i => if i ∈ s.vault.fallen then s.vault.fallen else s.vault.fallen ++ [i] | _ => s.vault.fallen
/-- The state y with the given falls and seals. -/
abbrev reset (y : Mid G) (F : List (Party G)) (f : List ((Label × Dig × Party G) × Finset (Party G))) (r : List (Dig × Party G × Party G))
    (u : List ((Label × Dig × Party G) × Mark × Stream)) : Mid G :=
  { y with vault := { y.vault with fallen := F }, formed := f, fresh := r, held := u }
theorem gone_after {x : Svc G} {s y : Mid G} {f r u j} (h : j ∈ gone s) : j ∈ gone (reset y (after x s) f r u) := by
  rw [mem_gone] at h ⊢
  show j ∈ after x s
  unfold after; split
  · split_ifs; exacts [h, List.mem_append_left _ h]
  · exact h
/-- They neither read nor change the seals. -/
theorem flat_eq {x : Svc G} (h : flat x) (g i g' i' : Bool) (s : Mid G) (f r u) : mid g i x { s with formed := f, fresh := r, held := u } =
    (fun y => (y.1, reset y.2 (after x s) f r u)) <$> mid g' i' x s := by
  rcases x with z | x | z | j | ⟨j, x⟩
  · rfl
  · cases h
  · rfl
  · simp only [mid, after]; split_ifs
    · rfl
    · simp only [Vault.fell, _root_.map_bind, map_pure]
  simp only [mid]; split_ifs
  · rfl
  cases x with
  | check => simp only [Mid.want]; split_ifs <;> rfl
  | pub | close | due | expects => cases h
  | _ => rfl
theorem flat_soft {x : Svc G} (h : flat x) (b : Bool) (s : Mid G) : soft b x s = mid true true x s := by
  rcases x with z | x | z | j | ⟨j, x⟩
  · rfl
  · cases h
  · rfl
  · rfl
  cases x <;> first | rfl | cases h
theorem flat_redrawing {x : Svc G} (h : flat x) (s : Mid G × Picks G) : redrawing x s = (fun r => (r.1, r.2, s.2)) <$> low (mid true false x s.1) := by
  rcases x with z | x | z | j | ⟨j, x⟩
  · rfl
  · cases h
  · rfl
  · rfl
  cases x <;> first | rfl | cases h
theorem mem_others {S : Finset (Party G)} {i j : Party G} : j ∈ others S i ↔ j ∈ S.erase i := Finset.mem_sort _
theorem nodup_others (S : Finset (Party G)) (i : Party G) : (others S i).Nodup := Finset.sort_nodup ..
theorem kept_init (K : Keys G) : Kept ({ vault := { keys := K } } : Mid G) := ⟨nofun, nofun, nofun, nofun⟩
theorem Kept.after {s : Mid G} (k : Kept s) (x : Svc G) (y : Mid G) : Kept (reset y (after x s) s.formed s.fresh s.held) :=
  ⟨k.agree, k.fresh, fun l v i S e j m u => k.old l v i S e j m fun w => u (gone_after w), k.held⟩
theorem mem_news {s : Mid G} {l v S i j} : j ∈ news s l v S i ↔ j ∈ others S i ∧ j ∉ gone s ∧ ¬ s.Gave l v j := by simp [news]
theorem lookup_mem {A B : Type} [BEq A] [LawfulBEq A] {l : List (A × B)} {a b} (h : l.lookup a = some b) : (a, b) ∈ l := by
  induction l with
  | nil => cases h
  | cons x l ih =>
    obtain ⟨k, y⟩ := x
    by_cases c : a = k
    · subst c; simp only [List.lookup_cons, BEq.rfl, Option.some.injEq] at h; exact h ▸ .head _
    · rw [List.lookup_cons, beq_false_of_ne c] at h; exact .tail _ (ih h)
theorem lookup_of_mem {A B : Type} [BEq A] [LawfulBEq A] {l : List (A × B)} {a b} (h : (a, b) ∈ l) : (l.lookup a).isSome := by
  induction l with
  | nil => cases h
  | cons x l ih =>
    obtain ⟨k, y⟩ := x
    by_cases c : a = k
    · subst c; simp
    · rw [List.lookup_cons, beq_false_of_ne c]; exact ih ((List.mem_cons.1 h).resolve_left fun e => c (congrArg Prod.fst e))
section
variable {s : Mid G} {l l' : Label} {v v' : Dig} {S : Finset (Party G)} {i i' : Party G} {held}
theorem formedBy_lookup : (formedBy s l v S i held).formed.lookup (l', v', i') = if (l', v', i') = (l, v, i) then some S else s.formed.lookup (l', v', i') := by
  simp only [formedBy, List.lookup_cons]; split_ifs with c
  · rw [c, BEq.rfl]
  · rw [beq_false_of_ne c]
theorem gave_formedBy : (formedBy s l v S i held).Gave l' v' i' ↔ (l', v', i') = (l, v, i) ∨ s.Gave l' v' i' := by
  unfold Mid.Gave; rw [formedBy_lookup]; split_ifs with c <;> simp [c]
/-- All who gave on a hash did so under one label and among one set. -/
theorem Kept.same (k : Kept s) {S'} (h : s.formed.lookup (l, v, i) = some S) (h' : s.formed.lookup (l', v, i') = some S') : l' = l ∧ S' = S :=
  k.agree _ (lookup_mem h) _ (lookup_mem h') rfl
theorem Kept.formed (k : Kept s) (ag : s.Agrees l v S) (new : ¬ s.Gave l v i)
    (hh : if news s l v S i = [] then held = [] else ∃ z, held = [((l, v, i), z)]) : Kept (formedBy s l v S i held) := by
  have up {a} (h : (s.held.lookup a).isSome) : ((held ++ s.held).lookup a).isSome := by
    obtain ⟨z, e⟩ := Option.isSome_iff_exists.1 h; exact lookup_of_mem (List.mem_append_right _ (lookup_mem e))
  refine ⟨fun y m z m' e => ?_, fun w j a m => ?_, fun l' v' i' S' e j m u => ?_, fun l' v' i' h => ?_⟩
  · rcases List.mem_cons.1 m with rfl | m <;> rcases List.mem_cons.1 m' with rfl | m'
    · exact ⟨rfl, rfl⟩
    · exact ag z m' e
    · exact (ag y m e.symm).imp Eq.symm Eq.symm
    · exact k.agree y m z m' e
  · rcases List.mem_append.1 m with m | m
    · obtain ⟨j', mj, e⟩ := List.mem_map.1 m
      cases e
      rw [if_neg (List.ne_nil_of_mem mj)] at hh
      obtain ⟨z, rfl⟩ := hh
      exact ⟨l, S, by rw [formedBy_lookup, if_pos rfl], (mem_news.1 mj).1, lookup_of_mem (.head _)⟩
    · obtain ⟨l', S', e, mj, h⟩ := k.fresh w j a m
      refine ⟨l', S', ?_, mj, up h⟩
      rw [formedBy_lookup, if_neg fun c => new (by cases c; unfold Mid.Gave; rw [e]; rfl), e]
  · rw [formedBy_lookup] at e
    split_ifs at e with c
    · cases c; cases e
      by_cases g : s.Gave l v j
      exacts [.inl (gave_formedBy.2 (.inr g)), .inr (List.mem_append_left _ (List.mem_map.2 ⟨j, mem_news.2 ⟨m, u, g⟩, rfl⟩))]
    · exact (k.old _ _ _ _ e j m u).imp (fun g => gave_formedBy.2 (.inr g)) (List.mem_append_right _)
  · obtain ⟨z, e⟩ := Option.isSome_iff_exists.1 h
    rcases List.mem_append.1 (lookup_mem e) with m | m
    · split_ifs at hh
      · subst hh; cases m
      · obtain ⟨z, rfl⟩ := hh; cases List.mem_singleton.1 m; exact gave_formedBy.2 (.inl rfl)
    · exact gave_formedBy.2 (.inr (k.held _ _ _ (lookup_of_mem m)))
end

/-! ## The steps -/
def Drawing : Prop := ∀ (G : Setup) (B : Caller (Svc.Ans (G := G))) m ε, (guarded G).chance B ≤ (Redraw.game Stream false m ε).chance ((toRedraw G).run B)
def Keeping : Prop := ∀ (G : Setup) (B : Caller (Svc.Ans (G := G))) M, Law.Calls (· matches .want _ (.close ..)) (B ()) M →
  (Redraw.game Stream true M (1 / 2 ^ 384)).chance ((toRedraw G).run B) ≤ (softened G true).chance B
def Hiding : Prop := ∀ G : Setup, (hider G).Ok ∧ Hide.Hidden (hider G) (1 / 2 ^ 384)
def Shutting : Prop := ∀ (G : Setup) (B : Caller (Svc.Ans (G := G))), (softened G false).chance B ≤ (shut G).chance B
end MoulinMajority.Adaptive.Sealed.OnBytes.Seal
