import Sylvanite.Proof.Defs.Tokens.Alike
import Sylvanite.Proof.Impl.Tokens.ClientSame
import Sylvanite.Proof.Impl.Tokens.ClientMore
/-! The statements of Proof/Defs/Tokens/Alike.lean. -/
open Aeneas Aeneas.Std sylvanite_tokens
namespace Sylvanite.Impl.Tok.Cl
open Sylvanite.Tok Sylvanite.Tok.Client

theorem pick_of_mem {N A} {k} {p : Plan} {l : List (Cred N A)} {x} (m : x ∈ l) (h : p.Live k x) (t : p.Takes x) :
    ∃ y, (pick k p l).1 = some y := by
  induction l with
  | nil => cases m
  | cons y l ih =>
    simp only [pick]
    split_ifs with a b
    · exact ⟨_, rfl⟩
    · exact ih ((List.mem_cons.1 m).resolve_left fun e => b (e ▸ t))
    · exact ih ((List.mem_cons.1 m).resolve_left fun e => a (e ▸ h))

theorem direct : Runs.Direct := by
  rintro c o field origin now o₁ b hr hs hm ⟨w, dg, ext, len, ew, ver, ⟨i, y, f, rfl, rfl⟩, x, mx, lx, ex, dx, tx⟩
  obtain ⟨o', h⟩ := reach_rel hr
  obtain ⟨n, e, h₁⟩ := h.move (.begin 0#u8 field origin now)
  obtain rfl : n = o₁ := Option.some.inj (e.symm.trans hm)
  obtain ⟨hy, ⟨q, -⟩ | ⟨-, q⟩⟩ := (h₁.for_iff ..).2 f
  · cases q
  have st : start (cfgV c) o'.mem 0 (bytesV field.val) (bytesV origin.val) now.val =
      (({ o'.mem with shown := true }, .takeRead (plan (cfgV c) 0 i now.val), .readW) : Next L Bytes Bytes Bytes) := by
    have s : o'.mem.shown = false := (congrArg Memory.shown h.mem).symm.trans hs
    have := First.choose hy q
    simp only [moveOf, Obj.move] at this
    rw [start, if_neg (by decide), if_pos rfl, this]; simp [s]
  have nw : n.now.val = now.val := h₁.now.symm
  have tl : till (cfgV c) now.val = Runs.till c n := h₁.till
  generalize e₁ : o'.move _ _ = o₁' at h₁
  have p₁ : o₁'.pos = .takeRead (plan (cfgV c) 0 i now.val) ∧ o₁'.act = .readW := by
    subst e₁; simp only [moveOf, Obj.move]; erw [st]; exact ⟨rfl, rfl⟩
  obtain ⟨r, er, q1⟩ := ok_of (c_read_wallet b.deref)
  cases Result.ok_injective (er.symm.trans ew)
  rw [deref_val', ← vV_eq] at q1
  have cell : (cfgV c).cells.getD i ⟨[], []⟩ = cellV y := by rw [List.getD_eq_getElem?_getD, hy]; rfl
  obtain ⟨z, ez⟩ := pick_of_mem (k := (cfgV c).kind.value) (p := plan (cfgV c) 0 i now.val) (List.mem_map_of_mem (f := credV) mx)
    ((h₁.live (nw.symm.trans h₁.now.symm) x).2 lx) ⟨ex.trans_eq tl.symm, by simp only [plan, cell]; exact ⟨dx, tx⟩⟩
  obtain ⟨o₂, e₂, h₂⟩ := h₁.move (.got (.Bytes b))
  have s₂ : step (cfgV c) o₁'.mem o₁'.pos (evOf o₁'.act (.Bytes b)) = (o₁'.mem, .takeSwap z,
      .swapW (vV b) ⟨w.version.val + 1, (pick (cfgV c).kind.value (plan (cfgV c) 0 i now.val) (w.held.val.map credV)).2⟩) := by
    have a : (vV b).length ≤ maxRecord := by simpa [maxRecord] using len
    have t : w.version.val < top := by unfold top; omega
    rw [p₁.1, p₁.2]
    simp only [evOf, eventV, BEvent.wallet, if_pos a, ← q1, Option.map_some, step, Event.toWallet, walletV, if_pos t, orStop, ez,
      Option.elim]
  generalize e₃ : o₁'.move _ _ = o₂' at h₂
  have p₂ : o₂'.pos = .takeSwap z ∧ ∃ v, o₂'.act = .swapW (vV b) v := by
    subst e₃; simp only [moveOf, Obj.move, s₂]; exact ⟨trivial, _, rfl⟩
  obtain ⟨pz, v, av⟩ := p₂
  obtain ⟨o₃, e₄, h₃⟩ := h₂.move (.got (.Flag true))
  have a₃ := h₃.act
  simp only [moveOf, Obj.move, pz, av, evOf, eventV, BEvent.plain, step, Event.toFlag, orStop, if_true, finish, Action.bytes] at a₃
  obtain ⟨r, ea, hr⟩ := inv_read (h₁.act.trans (congrArg Action.bytes p₁.2))
  obtain ⟨r', u, new, es, hr', hu, -⟩ := inv_swap (h₂.act.trans (congrArg Action.bytes av))
  obtain rfl : r = 2#u8 := byte_eq hr
  obtain rfl : r' = 2#u8 := byte_eq hr'
  obtain rfl : u = b := vec_inj hu
  obtain ⟨hd, eh⟩ : ∃ hd, o₃.act = .Header hd := by
    cases q : o₃.act <;> rw [q] at a₃ <;> first | exact ⟨_, rfl⟩ | cases a₃
  exact ⟨ea, o₂, new, o₃, hd, e₂, es, e₄, eh⟩

theorem from_list {c : Config L} {m a ev p} (h : (step c m a ev : Next L Bytes Bytes Bytes).2.1 = .dueSwap p) :
    ∃ q old new, a = .list q old new := by
  cases a
  case list => exact ⟨_, _, _, rfl⟩
  all_goals
    exfalso; revert h
    simp only [step, orStop, orRefund, stop, finish, refund, retry, needKey, haveKey, keyGet, blinded, Option.elim]
    repeat' split
    all_goals nofun

theorem settled {c : Config L} {o : MObj} (h : o.Reach c) {p} (e : o.pos = .dueSwap p) :
    ∃ d, o.Uses c d ∧ p.key = lasting c p d := by
  cases h with
  | init => cases e
  | @move o mv h =>
    cases mv with
    | begin =>
      exfalso; revert e
      simp only [Obj.move, start, stop]
      repeat' split
      all_goals nofun
    | got ev =>
      obtain ⟨q, old, new, a⟩ := from_list e
      have g := h.good.2
      simp only [Obj.move, a, step, orStop] at e g ⊢
      have nw : q.now = o.now := g.2.1.1.2.1
      split at e
      · cases e
      rename_i t ht
      obtain rfl : ev = .bytes t := by
        cases ev <;> simp only [Event.toBytes] at ht <;> first | cases ht | (split at ht <;> cases ht; rfl)
      unfold listed at e
      repeat' split at e
      all_goals cases e
      exact ⟨_, ⟨t, by rw [g.1]; exact .head _, nw ▸ ‹L.list _ _ q.now = _›⟩, rfl⟩

theorem key_passes {w lag k Read S c l i o c' l' i' o' p p' e} (H : Keys.Common w lag k Read S)
    (U : Runs.User c l k Read i) (U' : Runs.User c' l' k Read i') (v : Runs.Visits c l i o) (v' : Runs.Visits c' l' i' o')
    (a : o.pos = .DueSwap p) (a' : o'.pos = .DueSwap p') (q : Runs.begun (c i) o = Runs.begun (c' i') o')
    (z : Runs.till (c i) o = Runs.till (c' i') o') (g : o'.now.val + lag < Runs.till (c i) o) (x : p.key = some e) :
    p'.key = some e := by
  obtain ⟨m, h⟩ := reach_rel (reach_after U.ok v.choose_spec.2)
  obtain ⟨m', h'⟩ := reach_rel (reach_after U'.ok v'.choose_spec.2)
  have pm : m.pos = .dueSwap (planV p) := h.pos.symm.trans (congrArg atV a)
  have pm' : m'.pos = .dueSwap (planV p') := h'.pos.symm.trans (congrArg atV a')
  have i₁ := h.reach.good.2
  have i₂ := h'.reach.good.2
  dsimp only at i₁ i₂
  rw [pm] at i₁; rw [pm'] at i₂
  obtain ⟨-, -, ⟨-, -, d, u, hk, -⟩, -⟩ := i₁
  obtain ⟨-, ⟨⟨-, n', -, t'⟩, -⟩, -⟩ := i₂
  obtain ⟨d, rfl, w₁⟩ := h.uses u
  obtain ⟨e₀, e₁, ⟨t, ht, ct⟩, hz⟩ := h.current d (hk.2 _ (congrArg (Option.map entryV) x))
  obtain rfl := entryV_inj e₁
  obtain ⟨d', u', k'⟩ := settled h'.reach pm'
  obtain ⟨d', rfl, w₂⟩ := h'.uses u'
  have b := (H.back d.listed _ d'.listed _ t t _ (U.given o d v w₁) (U'.given o' d' v' w₂) (ht ▸ Nat.sub_le ..)
    ((ht.trans q) ▸ Nat.sub_le ..) (U.kind ▸ ct)).1 rfl (g.trans_le hz)
  obtain ⟨r, er, qr⟩ := ok_of (c_current d' (c' i').kind.value t)
  rw [U'.kind] at er
  cases Result.ok_injective (er.symm.trans b)
  refine Option.map_injective entryV_inj (k'.trans ?_)
  have : begun (cfgV (c' i')) (planV p').now = t.val := by rw [n', h'.now, ht, q]; rfl
  rw [lasting, this, show L.current (consV d') (cfgV (c' i')).kind.value t.val = _ from qr.symm]
  simp only [Option.map_some, Option.filter_some, t', h'.till, ← z]
  exact if_pos (decide_eq_true hz)

theorem same_choice : Runs.SameChoice := by
  intro w lag k Read S c l i o c' l' i' o' H U U' v v'
  refine ⟨fun p p' a a' q pe g => ?_, fun u f b n u' f' b' n' a a' e₁ e₂ => ?_⟩
  · have z : Runs.till (c i) o = Runs.till (c' i') o' := by rw [Runs.till, Runs.till, q, pe]
    refine Option.ext fun e => ⟨key_passes H U U' v v' a a' q z (by omega), key_passes H U' U v' v a' a q.symm z.symm (by omega)⟩
  · obtain ⟨d, x, y⟩ := rust_postUrl _ _ _ _ _ _ (reach_after U.ok v.choose_spec.2) a
    obtain ⟨d', x', y'⟩ := rust_postUrl _ _ _ _ _ _ (reach_after U'.ok v'.choose_spec.2) a'
    rw [H.uri _ _ _ _ (U.given o d v x) (U'.given o' d' v' x')] at y
    unfold accept.request_url at y y'
    rw [e₁, e₂, y'] at y
    cases Result.ok_injective y; rfl

theorem marks_of {c o old new} (hr : Runs.Reach c o) (a : o.act = .Swap 0#u8 old new) : ∃ i t, i < (cfgV c).cells.length ∧
    o.field.val.map (·.val) = [i] ∧ Rec.readTimes (vV old) = some t ∧ t[i]? ≠ some (tick (cfgV c) o.now.val) ∧
    Rec.readTimes (vV new) = some (marked t (cfgV c).cells.length i (tick (cfgV c) o.now.val)) := by
  obtain ⟨o', h⟩ := reach_rel hr
  have ha : o'.act = .swap 0 (vV old) (vV new) := by
    have := a ▸ h.act
    cases q : o'.act <;> rw [q] at this <;> first | (cases this; done) | (cases this; rfl)
  obtain ⟨hi, hp⟩ := h.reach.at ha
  obtain ⟨p, e⟩ : ∃ p, o'.pos = .dueSwap p := by
    revert hi; cases o'.pos <;> simp [Client.Inv, Action.ends]
  rw [e] at hi
  obtain ⟨-, ⟨⟨-, -, ⟨y, ⟨hy, f⟩, -⟩, -⟩, op, -⟩, -, m⟩ := hi
  obtain ⟨t, a₁, a₂, a₃⟩ := m _ _ rfl
  rw [h.now] at a₂ a₃
  obtain ⟨-, f⟩ | ⟨f, -⟩ := f
  swap; · omega
  refine ⟨p.cell, t, (List.getElem?_eq_some_iff.1 hy).1, ?_, a₁, a₂, a₃ ▸ Rec.readTimes_enc ⟨?_, fun x hx => ?_⟩⟩
  · rw [← f, h.field, bytesV, List.map_map]; rfl
  · have := h.ok.cells.1; simp only [marked, List.length_map, List.length_range]; omega
  · obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx
    split
    · exact lt_of_le_of_lt (min_le_right ..) (by decide)
    · rw [List.getD_eq_getElem?_getD]
      cases q : t[j]? with
      | none => simp
      | some z => exact (Rec.readTimes_ok a₁).2 _ (List.mem_of_getElem? q)

theorem tries_inv {c s b l} (h : Runs.Tries c s b l) (f) : (∀ i, Runs.Reach c (s i)) ∧
    ((l.filter (·.1 = f)).Pairwise (fun later earlier => earlier.2 ≤ later.2) →
      (∀ x ∈ l.filter (·.1 = f), x.2 + 1 < 2 ^ 64) → (l.filter (·.1 = f)).Nodup ∧
      ∀ x ∈ l.filter (·.1 = f), ∃ i t y, i < (cfgV c).cells.length ∧ f.map (·.val) = [i] ∧ Rec.readTimes b = some t ∧
        y ∈ l.filter (·.1 = f) ∧ x.2 ≤ y.2 ∧ t[i]? = some (y.2 + 1)) := by
  have up {s : ℕ → Runs.Run} {i mv o} (r : ∀ i, Runs.Reach c (s i)) (e : (s i).move c mv = some o) (j) :
      Runs.Reach c (Function.update s i o j) := by
    rw [Function.update_apply]; split; exacts [.move mv (r i) e, r j]
  induction h with
  | init b hc hm => exact ⟨fun _ => .init hc hm, fun _ _ => ⟨.nil, nofun⟩⟩
  | move _ e _ ih => exact ⟨up ih.1 e, ih.2⟩
  | @swap s b l i old new ev o _ a hb e ih =>
    refine ⟨up ih.1 e, ?_⟩
    obtain ⟨j, t, hj, fj, r, n, r'⟩ := marks_of (ih.1 i) a
    replace r : Rec.readTimes (Runs.str old) = some t := r
    have get (k z) (hk : k < (cfgV c).cells.length) : (marked t (cfgV c).cells.length j z)[k]? =
        some (if k = j then z else t.getD k 0) := by simp [marked, hk]
    by_cases q : (s i).field.val = f
    · rw [List.filter_cons_of_pos (by simpa using q)]
      intro pw lt
      obtain ⟨le, pw⟩ := List.pairwise_cons.1 pw
      obtain ⟨nd, all⟩ := ih.2 pw fun x m => lt x (.tail _ m)
      have tk : tick (cfgV c) (s i).now.val = Runs.begun c (s i) + 1 :=
        min_eq_left (by have := lt _ (.head _); change Runs.begun c (s i) + 1 ≤ _; unfold top; dsimp only at this; omega)
      rw [tk] at n r'
      rw [q] at fj
      refine ⟨List.nodup_cons.2 ⟨fun m => ?_, nd⟩, fun x m => ⟨j, _, _, hj, fj, r', .head _, ?_, by rw [get j _ hj, if_pos rfl]⟩⟩
      · obtain ⟨k, u, y, -, fk, ru, my, a₁, a₂⟩ := all _ m
        cases List.head_eq_of_cons_eq (fk.symm.trans fj)
        cases Option.some.inj (ru.symm.trans (hb ▸ r : Rec.readTimes b = _))
        exact n (a₂.trans (congrArg (some <| · + 1) (le_antisymm (le y my) a₁)))
      · rcases List.mem_cons.1 m with rfl | m
        exacts [le_rfl, le x m]
    · rw [List.filter_cons_of_neg (by simpa using q)]
      intro pw lt
      obtain ⟨nd, all⟩ := ih.2 pw lt
      refine ⟨nd, fun x m => ?_⟩
      obtain ⟨k, u, y, hk, fk, ru, my, a₁, a₂⟩ := all _ m
      cases Option.some.inj (ru.symm.trans (hb ▸ r : Rec.readTimes b = _))
      have ne : k ≠ j := fun z => q (List.map_injective_iff.2 (fun _ _ => UScalar.eq_of_val_eq) (fj.trans (z ▸ fk).symm))
      exact ⟨k, _, y, hk, fk, r', my, a₁, by rw [get k _ hk, if_neg ne, List.getD_eq_getElem?_getD, a₂]; rfl⟩

theorem one_try_each : Runs.OneTryEach := fun _ _ _ _ f h p q => ((tries_inv h f).2 p q).1

end Sylvanite.Impl.Tok.Cl
