import LedgerRules.WireFormMove
import LedgerRules.PoolPackParts
/-! Honest moves with parts, pool packs shown. -/
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace LedgerRules.Criterion.TwoOrders.WireForms.DroppedParts
open List
variable {W : Type} [DecidableEq W] {o : Ops W} {c : Core W} {F F' : Alt c} {w : World (pf o c F)} {X : List W × List (Doc W)} {E : Env W}
/-- an entry without parts (s0) and as shown (s) -/
inductive EP (E : Env W) (pk : Nat → Option (PackRec (pf o c F))) : Ev → Doc W → Doc W → Prop
  | same {e s} : Pool.seenE E.roles e = false → EP E pk e s s
  | none {v l} (r) : sees E l = true → pk v = none → EP E pk (.send v l) (.cons r (.n 0)) (.cons r (.n 0))
  | some {v l k} (r a b) : sees E l = true → pk v = some k → EP E pk (.send v l) (.cons r (.list [.n a, relW E k.rel, F.docPack k.pack.1, b]))
      (.cons r (.list [.n a, relW E k.rel, .cons (F.docPack k.pack.1) (.bag (k.pack.2.map ChainCircuits.Piece.doc)), b]))
def PoQ (F' : Alt c) (E : Env W) (w : World (pf o c F)) (X : List W × List (Doc W)) (i : Doc W) (v : World (pf o c F)) (v' : World (alt c F')) : Prop :=
  ∃ u e d d' s, v = World.emit u e d ∧ v' = (put F' u X).emit e d' ∧ DE F' F i e d' s ∧ u.K = w.K ∧ ∀ z, Le w z → EP E z.pack? e s d
theorem q_send (v l) (g : sees E l = true) : OR (PoQ F' E w X .nil) (step E w (.send v l)) (step E (put F' w X) (.send v l)) := by
  show OR _ (ite (v ≥ w.packs.length) _ _) (ite (v ≥ (put F' w X).packs.length) _ _)
  rw [put_len.2.1]; by_cases n0 : v ≥ w.packs.length; rw [if_pos n0, if_pos n0]; exact .none
  rw [if_neg n0, if_neg n0]; refine .some ?_
  have n : v < w.packs.length := by omega
  generalize (if sees E l = true then [v] else []) = s
  erw [put_pack (w := { w with sent := s ++ w.sent }) (X := X)]
  generalize q : World.pack? (c := pf o c F) _ v = a
  unfold shown; rw [g]; rcases a with _ | k
  · exact ⟨_, _, _, _, _, rfl, rfl, .none _, rfl, fun z le => .none _ g ((le.pack? n).trans q)⟩
  · dsimp only [Option.map_some]; erw [put_owed (w := { w with sent := s ++ w.sent }) (X := X)]
    exact ⟨_, _, _, _, _, rfl, rfl, .send .., rfl, fun z le => .some _ _ _ g ((le.pack? n).trans q)⟩
local macro "steps " h:ident : tactic => `(tactic| (simp only [step] at $h:ident; repeat' first
  | (replace $h := bind_some $h; obtain ⟨_, -, $h:ident⟩ := $h) | split at $h:ident))
def mkE : Ev → Bool | .prove .. | .agg .. => true | _ => false
def prvE : Ev → Bool | .prove .. => true | _ => false
theorem step_new {c : Core W} {w v : World c} {m} (hv : ∀ ch q co, (c.serve ch q co).2 = none) (g : basM m) (h : step E w m = some v) : ∃ e, v.ev = e :: w.ev ∧
    ((mkE e = false ∧ ∀ k, some k ∈ v.packs → some k ∈ w.packs.take w.packs.length ∧ (v.packs = w.packs ∨ v.packs = w.packs ++ [none])) ∨ ∃ z, v.packs = w.packs ++ [z] ∧
      ((isProve m = true ∧ (∃ r f t a b hs, e = .prove w.packs.length r f t a b hs z.isSome) ∧ ∀ k, z = some k → k.rel = w.t ∧
        ∃ a b ch p ss hs f d y, c.prove a b ch p ss hs f d (E.coin w.t) = some (k.pack, y)) ∨
      ∃ a t op args, e = .agg w.packs.length a t op args z.isSome ∧ ∀ k, z = some k → ∃ ch co st ks, args.mapM w.pack? = some ks ∧
        c.agg ch op (ks.map (·.pack)) co = some (k.pack, st))) := by
  obtain ⟨e, _, ev, _, y⟩ := step_said h
  refine ⟨e, ev, ?_⟩
  have bl : ∀ {tip b tab held vs hon}, (addBlock E w tip b tab held vs hon).packs = w.packs := by
    intros; rw [addBlock_eq]; cases btry E w _ _ _ _ _ _ <;> rfl
  have fd : ∀ {α} (f : α → List c.Note) (g : α → Option Nat) (k : α → Option NRef) (a : List α) (u : World c),
      (a.foldl (fun u x => u.name (f x) (g x) (k x)) u).packs = u.packs := fun f g k a => by
    induction a with | nil => exact fun _ => rfl | cons _ _ i => exact fun _ => i _
  have mk : mkE e = mkE e.req := by cases e <;> rfl
  have sm : v.packs = w.packs → ∀ k, some k ∈ v.packs → some k ∈ w.packs.take w.packs.length ∧ (v.packs = w.packs ∨ v.packs = w.packs ++ [none]) :=
    fun p k m => ⟨by rw [take_length, ← p]; exact m, .inl p⟩
  cases m with
  | prove =>
    simp only [step] at h
    obtain ⟨n, t, h⟩ := bind_some h; obtain ⟨a, p, h⟩ := bind_some h; obtain ⟨na, ta, h⟩ := bind_some h; obtain ⟨_, -, h⟩ := bind_some h
    cases h; refine .inr ⟨_, rfl, .inl ⟨rfl, ⟨_, _, _, _, _, _, by rw [Option.isSome_map]; exact (cons.inj ev).1.symm⟩, fun k hr => ?_⟩⟩
    replace hr := Option.map_eq_some_iff.1 hr; obtain ⟨_, hr, rfl⟩ := hr
    obtain ⟨_, _, hr⟩ := bind_some hr; obtain ⟨_, _, hr⟩ := bind_some hr; obtain ⟨⟨_, _, _⟩, q, hr⟩ := bind_some hr
    obtain ⟨_, _, hr⟩ := bind_some hr; obtain ⟨_, _, hr⟩ := bind_some hr; cases hr
    exact ⟨rfl, _, _, _, _, _, _, _, _, _, q⟩
  | agg _ _ op =>
    obtain ⟨_, _, h⟩ := bind_some h; obtain ⟨_, _, h⟩ := bind_some h; cases h
    refine .inr ⟨_, rfl, .inr ⟨_, _, _, _, (cons.inj ev).1.symm, fun k hr => ?_⟩⟩
    obtain ⟨ks, u, hr⟩ := bind_some hr
    cases op <;> (obtain ⟨an, ha, hr⟩ := bind_some hr; obtain ⟨⟨k, sp⟩, gg, hr⟩ := bind_some hr; obtain ⟨_, _, hr⟩ := bind_some hr
                  obtain ⟨cl, _, hr⟩ := bind_some hr; cases hr; exact ⟨_, _, _, ks, u, gg⟩)
  | offer => cases g
  | serve =>
    refine .inl ⟨by rw [mk, y]; rfl, ?_⟩; clear ev
    have : v.packs = w.packs ++ [none] := by
      obtain ⟨⟨_, q⟩, _, h⟩ := bind_some h; obtain ⟨_, _, h⟩ := bind_some h
      cases q <;> cases h <;> simp [hv, World.emit, World.save]
    exact fun k m => ⟨by rw [this] at m; simpa using m, .inr this⟩
  | plan =>
    obtain ⟨_, y⟩ := y; refine .inl ⟨by rw [mk, y]; rfl, sm ?_⟩; clear ev sm
    steps h <;> cases h <;> first | rfl | (generalize hw : List.foldl _ _ _ = w1; exact show w1.packs = w.packs from hw ▸ fd ..)
  | join =>
    refine .inl ⟨by rw [mk, y]; rfl, sm ?_⟩; clear ev sm y
    steps h <;> cases h <;> first | (generalize hw : List.foldl _ _ _ = w1; exact show w1.packs = w.packs from hw ▸ fd ..) | rfl
  | mine | forge => refine .inl ⟨by rw [mk, y]; rfl, sm ?_⟩; clear ev sm; steps h <;> cases h <;> first | exact bl | rfl
  | job => obtain ⟨_, _, _, _, y⟩ := y; refine .inl ⟨by rw [mk, y]; rfl, sm ?_⟩; clear ev sm; steps h <;> cases h <;> rfl
  | answer => obtain ⟨_, y⟩ := y; refine .inl ⟨by rw [mk, y]; rfl, sm ?_⟩; clear ev sm; steps h <;> cases h <;> rfl
  | deliver _ n => refine .inl ⟨by rw [mk, y]; rfl, sm ?_⟩; clear ev sm; steps h; cases h; obtain ⟨_, e⟩ := chg_eq w [sv n]; rw [e]; rfl
  | _ => refine .inl ⟨by rw [mk, y]; rfl, sm ?_⟩; clear ev sm; steps h <;> cases h <;> rfl
theorem pv_ev {c : Core W} : ∀ (ms : List (Move c)) {w}, run E (World.start c) ms.reverse = some w → ms.map isProve = w.ev.map prvE
  | [], _, r => by cases r; rfl
  | m :: ms, w, r => by
    rw [run_snoc] at r; obtain ⟨u, ru, s⟩ := bind_some r
    obtain ⟨e, _, a, _, t⟩ := step_said s
    rw [a, map_cons, map_cons, pv_ev ms ru, show prvE e = prvE e.req by cases e <;> rfl]
    cases m <;> (repeat' first | rw [show e.req = _ from t] | obtain ⟨_, t⟩ := t) <;> rfl
theorem plan_pk {c : Core W} {w v : World c} {p d tip q tape} (h : step E w (.plan p d tip q tape) = some v) : ∃ a b d e f g i j k l n hk ok,
    v.ev.head? = some (.plan a b d e f g i j k l n hk tape ok) ∧ (hk.all (· == 0) = true → ∀ x, .word x ∈ q.chg :: q.outs.map (·.1) → ∃ a, pkOf c E a = x) := by
  obtain ⟨_, -, h⟩ := bind_some h; obtain ⟨_, -, h⟩ := bind_some h
  replace h := bind_some h; obtain ⟨outs, ho, h⟩ := h
  replace h := bind_some h; obtain ⟨chg, hc, h⟩ := h
  have k : ∀ f : W → Nat, ((outs.map Prod.fst ++ [chg]).map fun k => if (acctOf c E k).isSome then 0 else f k + 1).all (· == 0) = true →
      ∀ x, .word x ∈ q.chg :: q.outs.map (·.1) → ∃ a, pkOf c E a = x := fun f a x m => by
    have : x ∈ outs.map Prod.fst ++ [chg] := by
      rcases mem_cons.1 m with m | m
      · rw [(payee_key hc).1, ← m]; exact mem_append_right _ (.head _)
      · rw [(outs_key (g := gco E _) ho).1, map_map]; refine mem_append_left _ ?_
        obtain ⟨y, u, e⟩ := mem_map.1 m; obtain ⟨i, u⟩ := getElem?_of_mem u
        exact mem_map.2 ⟨((pkey E c y.1, y.2), i), mk_mem_zipIdx_iff_getElem?.2 (by simp [u]), by rw [e]; rfl⟩
    have := all_eq_true.1 a _ (mem_map_of_mem this); split at this
    · obtain ⟨a, e⟩ := Option.isSome_iff_exists.1 ‹_›; exact ⟨a, beq_iff_eq.1 (find?_some (p := fun a => pkOf c E a == x) e)⟩
    · simp at this
  dsimp only at h
  split at h
  · cases h; exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, rfl, k _⟩
  · split at h <;> (cases h; exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, rfl, k _⟩)
end LedgerRules.Criterion.TwoOrders.WireForms.DroppedParts
