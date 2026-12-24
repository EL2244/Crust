import DevicePrivacy.LedgerRules.ReleaseWordsStep
import DevicePrivacy.MirrorNamespace
mirror
open DevicePrivacy
set_option linter.unusedSectionVars false
namespace DevicePrivacy.LedgerRules.Criterion
open LedgerRules.ChainCircuits
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} {low ar} {E : Env W} {w v : World (coreQ o P Hs low ar)}
theorem fm_mapM {α β γ} {f : α → Option β} (g : β → γ) : ∀ {l : List α} {r}, l.mapM f = some r → (l.filterMap fun a => (f a).map g) = r.map g
  | [], _, e => by cases e; rfl
  | a :: l, _, e => by
    rw [List.mapM_cons] at e
    replace e := bind_some e; obtain ⟨y, p, e⟩ := e
    replace e := bind_some e; obtain ⟨r, q, e⟩ := e
    cases e; simp only [List.filterMap_cons, p, Option.map_some, fm_mapM g q, List.map_cons]
local macro "nb" : tactic => `(tactic| exact big_shown nofun nofun)
theorem step_nx {G} (i : Inv E w G) {m} (h : step E w m = some v) : Nx E w v m := by
  cases m with
  | plan => exact nx_plan h
  | nop => cases h; exact { cs := ⟨_, _, rfl, rfl, .quiet nofun⟩ }
  | part => cases h
  | reveal x =>
    replace h := (ite_none h).2
    cases x with
    | note j => cases h; exact { cs := ⟨_, _, rfl, rfl, .quiet (by cases noteAt w j <;> exact nofun)⟩ }
    | plan r =>
      cases h; split
      · exact { cs := ⟨_, _, rfl, rfl, .quiet nofun⟩ }
      · next h => exact { cs := ⟨_, _, rfl, rfl, .other none rfl (.plan (Option.filter_eq_some_iff.1 h).1 (Option.filter_eq_some_iff.1 h).2 rfl)
          (.inl rfl) nofun ⟨nofun, nofun⟩ nofun nofun rfl nofun (.none rfl nofun nofun)⟩ }
    | _ => cases h; exact { cs := ⟨_, _, rfl, rfl, .quiet nofun⟩ }
  | join r hon hos =>
    replace h := bind_some h; obtain ⟨_, g, h⟩ := h
    have g := guard_some.1 g
    simp only [Bool.and_eq_true] at g
    obtain ⟨rfl, rfl⟩ := alone_of rfl g.1.1.2
    dsimp only at h
    generalize hw : List.foldl _ w _ = w1 at h
    obtain ⟨ns, rfl⟩ : ∃ ns, w1 = { w with names := ns } := hw ▸ fold_names (fun w x => ⟨_, rfl⟩) _ w
    cases h; exact { cs := ⟨_, _, rfl, rfl, .quiet nofun⟩ }
  | press r to =>
    cases (ite_none h).2
    split
    · exact { cs := ⟨_, _, rfl, rfl, .quiet (by nb)⟩ }
    dsimp only
    split <;> exact { cs := ⟨_, _, rfl, rfl, .quiet (by nb)⟩ }
  | pressX p s =>
    replace h := bind_some h; obtain ⟨_, g, h⟩ := h
    split at h <;> cases h
    · exact { cs := ⟨_, _, rfl, rfl, .quiet nofun (ec := .press)⟩ }
    · exact { cs := ⟨_, _, rfl, rfl, .other none rfl (.press ‹_› (.head _) rfl) (.inl rfl) nofun ⟨nofun, nofun⟩ nofun nofun rfl nofun .press⟩ }
  | prove r _ _ _ _ help =>
    replace h := bind_some h; obtain ⟨n, hn, h⟩ := h
    replace h := bind_some h; obtain ⟨an, -, h⟩ := h
    replace h := bind_some h; obtain ⟨na, -, h⟩ := h
    replace h := bind_some h; obtain ⟨_, g, h⟩ := h
    obtain rfl : help = [] := List.isEmpty_iff.1 (guard_some.1 g)
    dsimp only at h
    generalize e : (Option.filter _ _ >>= _ : Option (World _ × PackRec _)) = res at h
    cases h
    cases res with
    | none => exact { cs := ⟨_, _, rfl, rfl, .made (k := none) nofun nofun rfl⟩ }
    | some y =>
      replace e := bind_some e; obtain ⟨x, hx, e⟩ := e
      replace e := bind_some e; obtain ⟨hs, hh, e⟩ := e
      obtain rfl : [] = hs := Option.some.inj hh
      replace e := bind_some e; obtain ⟨⟨k', st, dk'⟩, pr, e⟩ := e
      replace e := bind_some e; obtain ⟨tb, rs, e⟩ := e
      replace e := bind_some e; obtain ⟨cl, re, e⟩ := e
      cases e
      obtain ⟨y, ey, hd⟩ : ∃ y : Body W × Nat × W, k'.1 = [y] ∧ y.1.toHd = x.plan.q.hd := by
        obtain ⟨z, e, e2⟩ := Option.map_eq_some_iff.1 pr
        obtain ⟨an, -, e⟩ := Option.bind_eq_some_iff.1 e
        replace e := bind_some e; obtain ⟨ws, hw, e⟩ := e
        replace e := bind_some e; obtain ⟨_, -, e⟩ := e
        replace e := bind_some e; obtain ⟨_, -, e⟩ := e
        cases e; exact ⟨_, (congrArg (·.1.1) e2).symm, rfl⟩
      refine { cs := ⟨_, _, rfl, rfl, .made (fun _ e => ?_) nofun rfl⟩ }
      cases e
      exact ⟨⟨[y], ey.trans (List.mergeSort_singleton y).symm⟩, .inl rfl, ⟨_, hh, .inr ⟨fun _ _ => rfl, r, x, y,
        (Option.filter_eq_some_iff.1 hx).1, (Option.filter_eq_some_iff.1 hx).2, rfl, ey, hd⟩⟩⟩
  | job r tip fee depth to =>
    replace h := bind_some h; obtain ⟨n, hn, h⟩ := h
    replace h := bind_some h; obtain ⟨_, -, h⟩ := h
    cases h
    have : ∀ (a s : Doc W) x, ¬ Big x (shown E to (.cons a (.set s))) := fun _ _ => by nb
    split <;> exact { cs := ⟨_, _, rfl, rfl, .quiet (this _ _)⟩ }
  | send j to =>
    have lt : j < w.packs.length := Nat.lt_of_not_ge fun q => nomatch (ite_eq_left q).symm.trans h
    cases ite_none' h
    generalize (if sees E to then [j] else []) ++ w.sent = l
    split
    · next e =>
      refine { cs := ⟨_, _, rfl, rfl, .quiet (by nb) (u := fun i q => ?_)⟩ }
      cases beq_iff_eq.1 (Bool.and_eq_true_iff.1 q).1
      have e : (w.packs[j]?).join = none := e
      exact (List.getElem?_eq_getElem lt).trans (congrArg some (by rw [List.getElem?_eq_getElem lt] at e; exact e))
    · unfold LedgerRules.shown
      cases s : sees E to
      · exact { cs := ⟨_, _, rfl, rfl, .quiet nofun (u := fun i q => nomatch s.symm.trans (Bool.and_eq_true_iff.1 q).2)⟩ }
      · exact { cs := ⟨_, _, rfl, rfl, .send ‹_› rfl rfl (congrArg (List.filter _ · ++ w.KC) List.map_map) (owes _ rfl _)⟩ }
  | agg a tip op args =>
    replace h := bind_some h; obtain ⟨n, hn, h⟩ := h
    replace h := bind_some h; obtain ⟨_, -, h⟩ := h
    cases h
    refine { cs := ⟨_, _, rfl, rfl, .made (fun _ e => ?_) (fun i q => beq_iff_eq.1 q ▸ List.getElem?_concat_length) rfl⟩ }
    replace e := bind_some e; obtain ⟨ks, hh, e⟩ := e
    cases op <;>
    · dsimp only at e
      replace e := bind_some e; obtain ⟨an, -, e⟩ := e
      replace e := bind_some e; obtain ⟨⟨k', st⟩, pr, e⟩ := e
      replace e := bind_some e; obtain ⟨_, -, e⟩ := e
      replace e := bind_some e; obtain ⟨cl, re, e⟩ := e
      cases e
      obtain ⟨z, e1, e2⟩ := Option.map_eq_some_iff.1 pr
      refine ⟨⟨_, (congrArg (·.1.1) e2).symm⟩, ?_, ⟨ks, hh, .inl rfl⟩⟩
      dsimp only
      cases f : List.find? _ ks with
      | none => exact .inl rfl
      | some y => exact .inr ⟨y, mapM_pack hh y (List.mem_of_find?_eq_some f), rfl, (pp_inj _ _).1 (beq_iff_eq.1 (List.find?_some f :))⟩
  | ask a j d tip pol to =>
    replace h := bind_some h; obtain ⟨n, hn, h⟩ := h
    replace h := bind_some h; obtain ⟨_, -, h⟩ := h
    dsimp only at h
    generalize Option.bind (Option.filter _ _) _ = res at h
    cases h
    refine { cs := ⟨_, _, rfl, rfl, .quiet ?_⟩ }
    cases res
    · nb
    · show ∀ x, ¬ Big x (shown E to (dl _ _))
      generalize List.mergeSort _ _ = s
      rcases three s with rfl | ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩ <;> nb
  | serve =>
    replace h := bind_some h; obtain ⟨⟨p, q⟩, hq, h⟩ := h
    replace h := bind_some h; obtain ⟨n, hn, h⟩ := h
    cases h
    refine { cs := ⟨_, _, rfl, rfl, .made (fun _ e => ?_) nofun rfl⟩ }
    cases q <;> cases e
  | answer t d tip st fs =>
    replace h := bind_some h; obtain ⟨_, -, h⟩ := h
    replace h := bind_some h; obtain ⟨_, g, h⟩ := h
    replace h := bind_some h; obtain ⟨⟨p, q⟩, -, h⟩ := h
    replace h := bind_some h; obtain ⟨n, hn, h⟩ := h
    replace h := bind_some h; obtain ⟨tb, -, h⟩ := h
    cases h
    refine { cs := ⟨_, _, rfl, rfl, .quiet ?_ (ec := .answer)⟩ }
    rcases three fs with rfl | ⟨a, rfl⟩ | ⟨a, b, _, rfl⟩
    · exact nofun
    · cases a <;> exact nofun
    · cases a <;> cases b <;> exact nofun
  | mine tip vs =>
    replace h := bind_some h; obtain ⟨n, hn, h⟩ := h
    replace h := bind_some h; obtain ⟨_, -, h⟩ := h
    split at h <;> cases h
    · exact { cs := ⟨_, _, rfl, rfl, .quiet nofun⟩ }
    next ks e =>
    rw [show (coreQ o P Hs low ar).mkBlk n.chain (ks.map (·.pack)) = Doc.sortOn o.lt (kP o P) (ks.map (·.pack.1)) from congrArg (Doc.sortOn _ _) List.map_map]
    rcases block_cases i tip (Doc.sortOn o.lt (kP o P) (ks.map (·.pack.1))) (ks.flatMap (·.tab)) (ks.flatMap fun k => ((coreQ o P Hs low ar).claims k.pack).2.filter w.log.contains) vs true with ⟨_, _, e⟩ | ⟨n, s, ep, fm, u, a, g, e1, e2, e3, e4, e5, e6, e7⟩
    · rw [e]; exact { cs := ⟨_, _, rfl, rfl, .quiet nofun⟩ }
    · exact ⟨⟨_, _, e1, e2.trans (by rw [fm_mapM (fun k => relW E k.rel) e]), .mine e a g e6⟩, e3, e4.trans (List.append_nil _).symm, .inr ⟨rfl, e5⟩, e7⟩
  | forge tip b =>
    replace h := bind_some h; obtain ⟨_, g, h⟩ := h
    replace h := bind_some h; obtain ⟨_, rs, h⟩ := h
    cases h
    rcases block_cases i tip b _ _ [] false with ⟨_, a, e⟩ | ⟨n, s, ep, fm, u, a, g, e1, e2, e3, e4, e5, e6, e7⟩
    · rw [e]; exact { cs := ⟨_, _, rfl, rfl, .fail rs a rfl rfl rfl⟩ }
    · exact ⟨⟨_, _, e1, e2, .forge rs a g e6⟩, e3, e4.trans (List.append_nil _).symm, .inr ⟨rfl, e5⟩, e7⟩
  | offer k =>
    replace h := bind_some h; obtain ⟨_, g, h⟩ := h
    replace h := bind_some h; obtain ⟨cl, e, h⟩ := h
    cases h
    exact { cs := ⟨_, _, rfl, rfl, .offer (y := ⟨k, cl, none, 0, 0, false, [], _, w.t⟩) rfl rfl rfl rfl rfl⟩ }
  | deliver _ x =>
    replace h := bind_some h; obtain ⟨_, g, h⟩ := h
    cases h; obtain ⟨_, e⟩ := chg_names w [sv x]; rw [e]
    have g := guard_some.1 g
    simp only [Bool.and_eq_true] at g
    exact { cs := ⟨_, _, rfl, rfl, .quiet nofun⟩, got := rfl, inbox := fun _ => snoc_or fun e => .inl (e ▸ g.1.1) }
  | credit a j d tip =>
    replace h := bind_some h; obtain ⟨n, hn, h⟩ := h
    cases h
    have p : ∀ (b b' : Bool) l p dk t ok k, Nx E w ((World.save (if b then { w with credits := l } else w) p dk t).emit (.credit a j tip ok)
        (if b' then .n k else .nil)) (.credit a j d tip) :=
      fun b b' _ _ _ _ _ _ => by cases b <;> cases b' <;> exact { cs := ⟨_, _, rfl, rfl, .quiet nofun⟩ }
    exact p ..
end DevicePrivacy.LedgerRules.Criterion
