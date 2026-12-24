import MoulinHelped.Sealed.OnBytes.Proof.SealsBase
/-! # The hosts between real and ideal seals

`toRedraw` draws the tags that nobody has read at a first close, and has the stream and the hashes under them set anew.
`soft b` keeps these values in private cells. Calls meet them at once if b holds, and else only after the tags have left. -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.Seal
open Classical Function Common Common.Hop MoulinMajority.Linking.Guess
open Moulin.Proof.Box (Ora)
open scoped ENNReal
variable {G : Setup} {α : Type}

/-- The calls that touch no seal. -/
def flat : Svc G → Bool
  | .ask (.cover ..) | .ask (.markHash ..) | .want _ (.pub (.cover ..)) | .want _ (.pub (.markHash ..))
  | .want _ (.close ..) | .want _ (.due ..) | .want _ (.expects ..) => false
  | _ => true
/-- The cells that these calls read. -/
def Plain : Cell G ⊕ Ora → Prop
  | .inl (.mark ..) | .inl (.cover ..) | .inl (.markHash ..) | .inl (.base (.cover ..)) | .inl (.base (.markHash ..)) => False
  | _ => True
/-- Calls of corrupt machines, and sets of more than 128 parties. -/
def bad : Svc G → Bool := fun | .want i (.close _ _ S ..) | .want i (.due _ S _) => i ∈ G.corrupt ∨ 128 < S.card | .want i _ => i ∈ G.corrupt | _ => false
/-- The honest parties among S whose tags for i on v have not left. -/
def news (s : Mid G) (l : Label) (v : Dig) (S : Finset (Party G)) (i : Party G) : List (Party G) :=
  (others S i).filter fun j => j ∉ G.corrupt ∧ ¬ s.Gave l v j
/-- The state after the first close of party i. -/
def formedBy (s : Mid G) (l : Label) (v : Dig) (S : Finset (Party G)) (i : Party G) (held : List ((Label × Dig × Party G) × Mark × Stream)) : Mid G :=
  { s with formed := ((l, v, i), S) :: s.formed, fresh := (news s l v S i).map (v, ·, i) ++ s.fresh, held := held ++ s.held }

/-! ## Values set anew -/
inductive Pt (G : Setup) | cover (l : Label) (y : Mark) (v : Dig) (i : Party G) | hash (v : Dig) (j i : Party G) (y : Mark)
abbrev Drawn (G : Setup) := Label × Party G × Party G × Dig → Option Mark
abbrev Boxed (G : Setup) := Redraw.Call (Pt G) (Party G → Mark)
abbrev Code (G : Setup) := Prog (Boxed G ⊕ Cell G ⊕ Ora) (Two (Redraw.Call.Reply Stream) (Below G))
def low (p : Low G α) : Code G α := p.via fun z => .ask (.inr z) .ret
def spot (x : Pt G) : Code G Stream := .ask (.inl (.ask x)) .ret
def markAt (s : Mid G) (d : Drawn G) (l : Label) (j i : Party G) (v : Dig) : Code G Mark :=
  (if j ∈ G.corrupt ∨ i ∈ G.corrupt then none else d (l, j, i, v)).elim (low (s.mark l j i v)) pure
def askAt : (x : Point G) → Code G x.Ans
  | .cover l y v i => spot (.cover l y v i)
  | .markHash v j i y => head <$> spot (.hash v j i y)
  | x => low (look (.base x))
/-- The expected tags: new ones from a, and the others as read. -/
def dueOf (all new : List (Party G)) (olds : List Mark) (a : Party G → Mark) : List Mark := List.zipWith (fun j o => if j ∈ new then a j else o) all olds
def points (l : Label) (v : Dig) (i : Party G) (all new : List (Party G)) (olds : List Mark) (a : Party G → Mark) : List (Pt G) :=
  .cover l (total (dueOf all new olds a)) v i :: new.map fun j => .hash v j i (a j)
def drawnBy (d : Drawn G) (l : Label) (v : Dig) (i : Party G) (new : List (Party G)) (a : Party G → Mark) : Drawn G :=
  fun k => if k.1 = l ∧ k.2.1 ∈ new ∧ k.2.2 = (i, v) then some (a k.2.1) else d k
def dueAt (s : Mid G) (d : Drawn G) (i : Party G) (l : Label) (v : Dig) (S : Finset (Party G)) : Code G (List Mark × Drawn G) :=
  let new := news s l v S i
  if s.Gave l v i ∨ new = [] then (·, d) <$> (others S i).mapM fun j => markAt s d l j i v else do
    let olds ← (others S i).mapM fun j => if j ∈ new then pure 0 else markAt s d l j i v
    let r ← .ask (.inl (.set ((unif (Party G → Mark)).map fun a => (points l v i (others S i) new olds a, a)))) .ret
    let a ← Option.elim r (sample (unif (Party G → Mark))) (pure ·.2)
    pure (dueOf (others S i) new olds a, drawnBy d l v i new a)
def closeAt (s : Mid G) (d : Drawn G) (i : Party G) (l : Label) (v : Dig) (S : Finset (Party G)) (last : Bool) (m : Bytes) :
    Code G (Closed × Mid G × Drawn G) := do
  let give ← (others S i).mapM fun j => markAt s d l i j v
  let due ← dueAt s d i l v S
  let hashes ← if last then ((others S i).zip due.1).mapM fun y => head <$> spot (.hash v y.1 i y.2) else pure []
  let pad ← spot (.cover l (total due.1) v i)
  pure ((give, hashes, under pad (List.replicate 48 0 ++ m)), if s.Gave l v i then s else formedBy s l v S i [], due.2)
def redrawing : (x : Svc G) → Mid G × Drawn G → Code G (x.Ans × Mid G × Drawn G)
  | .ask x, s | .want _ (.pub x), s => (·, s) <$> askAt x
  | .want i (.close l v S last m), s => if ¬ s.1.Agrees l v S then pure (([], [], []), s) else closeAt s.1 s.2 i l v S last m
  | .want i (.due v S y), s => if s.1.formed.lookup (.view, v, i) ≠ some S then pure (false, s) else
      (fun l => (decide (y = total l), s)) <$> (others S i).mapM fun j => markAt s.1 s.2 .view j i v
  | .want i (.expects v j y), s => if ¬ (∃ S ∈ s.1.formed.lookup (.view, v, i), j ∈ S.erase i) then pure (false, s) else
      (fun w => (decide (y = w), s)) <$> markAt s.1 s.2 .view j i v
  | x, s => (fun r => (r.1, r.2, s.2)) <$> low (mid true false false x s.1)
def toRedraw (G : Setup) : Common.Layer Unit (Svc.Ans (G := G)) Bool Unit (Redraw.Call.Reply (X := Pt G) (S := Party G → Mark) Stream) Bool where
  σ := Mid G × Drawn G
  Z := Cell G ⊕ Ora
  V := Below G
  ν := belowLaw G
  first _ := .draw (unif (Keys G)) fun K => .ret ((), { keys := K }, fun _ => none)
  host := redrawing
  last b s := pure (b && decide s.1.Apart)

/-! ## Values in private cells -/
/-- The points of the oracles, and the tests of a sum and of one tag. -/
inductive Spot (G : Setup)
  | point (x : Point G) | ora (z : Ora) | due (i : Party G) (v : Dig) (S : Finset (Party G)) (y : Mark) | expects (i : Party G) (v : Dig) (j : Party G) (y : Mark)
abbrev Spot.Ans : Spot G → Type | point x => x.Ans | ora z => z.Ans | _ => Bool
def sumAt (s : Mid G) (l : Label) (v : Dig) (S : Finset (Party G)) (i : Party G) : Low G Mark := total <$> (others S i).mapM fun j => s.mark l j i v
def peek (b : Bool) (s : Mid G) : (p : Spot G) → Low G p.Ans
  | .point (.cover l y v i) => match s.held.lookup (l, v, i), s.formed.lookup (l, v, i) with
    | some z, some S => if b ∨ s.Whole l v S then do if y = (← sumAt s l v S i) then pure z.2 else look (.base (.cover l y v i))
      else look (.base (.cover l y v i))
    | _, _ => look (.base (.cover l y v i))
  | .point (.markHash v j i y) => match s.formed.find? fun z => z.1.2 = (v, i) with
    | some z => if (v, j, i) ∈ s.fresh ∧ (b ∨ s.Gave z.1.1 v j) then do
        if y = (← s.mark z.1.1 j i v) then look (.markHash v j i) else look (.base (.markHash v j i y))
      else look (.base (.markHash v j i y))
    | none => look (.base (.markHash v j i y))
  | .point x => look (.base x)
  | .ora z => .ask (.inr z) .ret
  | .due i v S y => if s.formed.lookup (.view, v, i) ≠ some S ∨ ¬ b ∧ ¬ s.Whole .view v (S.erase i) then pure false else
      (fun w => decide (y = w)) <$> sumAt s .view v S i
  | .expects i v j y => if ¬ (∃ S ∈ s.formed.lookup (.view, v, i), j ∈ S.erase i) ∨ ¬ b ∧ j ∉ G.corrupt ∧ ¬ s.Gave .view v j then pure false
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
  | .ask x, s | .want _ (.pub x), s => (·, s) <$> peek b s (.point x)
  | .want i (.close l v S last m), s => if i ∈ G.corrupt ∨ ¬ s.Agrees l v S then pure (([], [], []), s) else softClose s i l v S last m
  | .want i (.due v S y), s => (·, s) <$> peek b s (.due i v S y)
  | .want i (.expects v j y), s => (·, s) <$> peek b s (.expects i v j y)
  | x, s => mid true true false x s
def softened (G : Setup) (b : Bool) : Game Unit (Svc.Ans (G := G)) Bool :=
  .on (belowLaw G) (.draw (unif (Keys G)) fun K => .ret ((), { keys := K })) (soft b) fun a s => pure (a && decide s.Apart)
/-- The point lies under a tag that has not left. -/
def struck (s : Mid G) : Spot G → Low G Bool
  | .point (.cover l y v i) => match s.held.lookup (l, v, i), s.formed.lookup (l, v, i) with
    | some _, some S => if s.Whole l v S then pure false else (fun w => decide (y = w)) <$> sumAt s l v S i
    | _, _ => pure false
  | .point (.markHash v j i y) => match s.formed.find? fun z => z.1.2 = (v, i) with
    | some z => if (v, j, i) ∈ s.fresh ∧ ¬ s.Gave z.1.1 v j then (fun w => decide (y = w)) <$> s.mark z.1.1 j i v else pure false
    | none => pure false
  | .due i v S y => if s.formed.lookup (.view, v, i) = some S ∧ ¬ s.Whole .view v (S.erase i) then (fun w => decide (y = w)) <$> sumAt s .view v S i
      else pure false
  | .expects i v j y => if (∃ S ∈ s.formed.lookup (.view, v, i), j ∈ S.erase i) ∧ j ∉ G.corrupt ∧ ¬ s.Gave .view v j then
      (fun w => decide (y = w)) <$> s.mark .view j i v else pure false
  | _ => pure false
def hider (G : Setup) : Hide.Host (Svc.Ans (G := G)) (Spot.Ans (G := G)) (Below G) where
  σ := Mid G
  ν := belowLaw G
  start := .draw (unif (Keys G)) fun K => .ret { keys := K }
  send := soft false
  read := peek
  hit := struck
/-- What the closes keep true: sealers are honest, one hash has one label and one set, and an honest tag has left or is counted as new. -/
structure Kept (s : Mid G) : Prop where
  honest : ∀ y ∈ s.formed, y.1.2.2 ∉ G.corrupt
  agree : ∀ y ∈ s.formed, s.Agrees y.1.1 y.1.2.1 y.2
  fresh : ∀ v j i, (v, j, i) ∈ s.fresh → j ∉ G.corrupt ∧ ∃ l S, s.formed.lookup (l, v, i) = some S ∧ j ∈ others S i ∧ (s.held.lookup (l, v, i)).isSome
  old : ∀ l v i S, s.formed.lookup (l, v, i) = some S → ∀ j ∈ others S i, j ∉ G.corrupt → s.Gave l v j ∨ (v, j, i) ∈ s.fresh
  held : ∀ l v i, (s.held.lookup (l, v, i)).isSome → s.Gave l v i

/-! ## Calls that touch no seal -/
theorem only_padOf {P : Cell G ⊕ Ora → Prop} (i : Party G) (S : Finset (Party G)) {f : Party G → Low G Lane} (h : ∀ j, Only P (f j)) :
    Only P (padOf i S f) := by
  unfold padOf
  refine Only.bind ?_ fun _ => trivial
  induction others S i with
  | nil => trivial
  | cons j l ih => rw [List.mapM_cons]; exact Only.bind (Only.bind (h j) fun _ => trivial) fun _ => Only.bind ih fun _ => trivial
/-- The stream of a pair before pads give way to strings. -/
def laneOf (K : Keys G) (i : Party G) (v : Dig) (j : Party G) : Low G Lane := if i ∈ G.corrupt ∨ j ∈ G.corrupt then
  look (.base (.keyed (K.1 (Sessions.pairOf i j)) (.pad v (Sessions.pairOf i j)))) else look (.pad v (Sessions.pairOf i j))
theorem lane_strict (s : Mid G) (r i v) : s.lane false r i v = laneOf s.keys i v := funext fun j => by
  unfold Mid.lane laneOf; cases r <;> simp
theorem padded_strict (s : Mid G) (i v S n own m) : s.padded false i v S n own m = (fun y => (leaves S n own i (m + y), { s with
    uses := (v, .inr (S, n, own)) :: s.uses, spoke := if (s.spoke.lookup (v, i)).isSome then s.spoke else ((v, i), m + y, m + y) :: s.spoke })) <$>
    padOf i S (laneOf s.keys i v) := by
  unfold Mid.padded; rw [lane_strict]
  refine congrArg _ (funext fun y => ?_)
  cases s.spoke.lookup (v, i) <;> rfl
theorem flat_only {x : Svc G} (h : flat x) (g i : Bool) (s : Mid G) : Only Plain (mid g i false x s) := by
  have e' (K : Keys G) (a v S) : Only Plain (padOf a S (laneOf K a v)) := only_padOf _ _ fun j => by
    unfold laneOf; split_ifs <;> exact ⟨trivial, fun _ => trivial⟩
  have e (a b v e) : Only Plain (s.echo a b v e) := by unfold Mid.echo; split_ifs <;> exact ⟨trivial, fun _ => trivial⟩
  have m {β γ} {p : Low G β} (f : β → γ) (h : Only Plain p) : Only Plain (f <$> p) := Only.bind h fun _ => trivial
  rcases x with z | x | z | p | j | ⟨j, x⟩
  · exact ⟨trivial, fun _ => trivial⟩
  · cases x <;> first | exact ⟨trivial, fun _ => trivial⟩ | cases h
  · exact ⟨trivial, fun _ => trivial⟩
  · trivial
  · trivial
  cases x with
  | pub x => cases x <;> first | exact ⟨trivial, fun _ => trivial⟩ | cases h
  | runKey => simp only [mid, Mid.want]; split_ifs <;> exact ⟨trivial, fun _ => trivial⟩
  | tag => exact m _ (e ..)
  | check => simp only [mid, Mid.want]; split_ifs; exacts [m _ (e ..), trivial]
  | deposit | verdict | padded => simp only [mid, Mid.want, lane_strict, padded_strict]; split <;> first | exact m _ (e' ..) | trivial
  | close | due | expects => cases h
  | _ => exact ⟨trivial, fun _ => trivial⟩
/-- They neither read nor change the seals. -/
theorem flat_eq {x : Svc G} (h : flat x) (g i i' : Bool) (s : Mid G) (f r u) : mid g i false x { s with formed := f, fresh := r, held := u } =
    (fun y => (y.1, { y.2 with keys := s.keys, formed := f, fresh := r, held := u })) <$> mid g i' false x s := by
  rcases x with z | x | z | p | j | ⟨j, x⟩
  · rfl
  · cases x <;> first | rfl | cases h
  · rfl
  · rfl
  · rfl
  cases x with
  | pub x => cases x <;> first | rfl | cases h
  | runKey => simp only [mid, Mid.want]; split_ifs <;> rfl
  | tag => simp only [mid, Mid.want, Mid.echo]; split_ifs <;> rfl
  | check => simp only [mid, Mid.want, Mid.echo]; split_ifs <;> rfl
  | deposit | verdict | padded =>
    simp only [mid, Mid.want, Mid.Serves, lane_strict, padded_strict, Bool.false_eq_true, false_and, or_false, if_false]
    split <;> first | rfl | simp only [Functor.map_map]
  | close | due | expects => cases h
  | _ => rfl
theorem flat_soft {x : Svc G} (h : flat x) (b : Bool) (s : Mid G) : soft b x s = mid true true false x s := by
  rcases x with z | x | z | p | j | ⟨j, x⟩
  · rfl
  · cases x <;> first | rfl | cases h
  · rfl
  · rfl
  · rfl
  cases x with
  | pub x => cases x <;> first | rfl | cases h
  | close | due | expects => cases h
  | _ => rfl
theorem flat_redrawing {x : Svc G} (h : flat x) (s : Mid G × Drawn G) : redrawing x s = (fun r => (r.1, r.2, s.2)) <$> low (mid true false false x s.1) := by
  rcases x with z | x | z | p | j | ⟨j, x⟩
  · rfl
  · cases x <;> first | rfl | cases h
  · rfl
  · rfl
  · rfl
  cases x with
  | pub x => cases x <;> first | rfl | cases h
  | close | due | expects => cases h
  | _ => rfl
theorem mem_others {S : Finset (Party G)} {i j : Party G} : j ∈ others S i ↔ j ∈ S.erase i := Finset.mem_sort _
theorem nodup_others (S : Finset (Party G)) (i : Party G) : (others S i).Nodup := Finset.sort_nodup ..
theorem kept_init (K : Keys G) : Kept ({ keys := K } : Mid G) := ⟨nofun, nofun, nofun, nofun, nofun⟩
theorem mem_news {s : Mid G} {l v S i j} : j ∈ news s l v S i ↔ j ∈ others S i ∧ j ∉ G.corrupt ∧ ¬ s.Gave l v j := by simp [news]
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
    · subst c; simp [List.lookup_cons]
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
theorem Kept.formed (k : Kept s) (hi : i ∉ G.corrupt) (ag : s.Agrees l v S) (new : ¬ s.Gave l v i)
    (hh : if news s l v S i = [] then held = [] else ∃ z, held = [((l, v, i), z)]) : Kept (formedBy s l v S i held) := by
  have up {a} (h : (s.held.lookup a).isSome) : ((held ++ s.held).lookup a).isSome := by
    obtain ⟨z, e⟩ := Option.isSome_iff_exists.1 h; exact lookup_of_mem (List.mem_append_right _ (lookup_mem e))
  refine ⟨fun y m => ?_, fun y m z m' e => ?_, fun w j a m => ?_, fun l' v' i' S' e j m u => ?_, fun l' v' i' h => ?_⟩
  · exact (List.mem_cons.1 m).elim (fun e => e ▸ hi) (k.honest y)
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
      exact ⟨(mem_news.1 mj).2.1, l, S, by rw [formedBy_lookup, if_pos rfl], (mem_news.1 mj).1, lookup_of_mem (.head _)⟩
    · obtain ⟨u, l', S', e, mj, h⟩ := k.fresh w j a m
      refine ⟨u, l', S', ?_, mj, up h⟩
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
def Drawing : Prop := ∀ (G : Setup) (B : Caller (Svc.Ans (G := G))) m ε, Law.Calls bad (B ()) 0 → (guarded G).chance B ≤ (Redraw.game Stream false m ε).chance ((toRedraw G).run B)
def Keeping : Prop := ∀ (G : Setup) (B : Caller (Svc.Ans (G := G))) M, Tame B M →
  (Redraw.game Stream true M (1 / 2 ^ 384)).chance ((toRedraw G).run B) ≤ (softened G true).chance B
def Hiding : Prop := ∀ G : Setup, (hider G).Ok ∧ Hide.Hidden (hider G) (1 / 2 ^ 384)
def Shutting : Prop := ∀ (G : Setup) (B : Caller (Svc.Ans (G := G))) M, Tame B M → (softened G false).chance B ≤ (shut G).chance B
end MoulinHelped.Sealed.OnBytes.Seal
