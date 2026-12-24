import Refine.OgiveGame.Proof.Score.Stage
import Refine.OgiveGame.Proof.Frame
/-! # Score -/
noncomputable section
namespace Refine.Ogive.Play
open Classical Function Common
open Common.Hop
open Single Scores
open _root_.Ogive (Hash Key Listed stream)
open _root_.Ogive.Three (pieces veils)
namespace Scores
variable {Y : Three.Setup} {W : World Y} {k : Ogive.Three.Keeper Y.Γ} {d : Hash} {L : Listed (Ogive.Three.After Y.Γ)}
  {P : Ogive.Three.Pool Y.Γ} {r : Ogive.Request Y.Γ}
/-- Score in the model, on a table. -/
theorem ev_score (hL : k.lists d = some L) (hP : k.pools L.pid = some P) :
    eval W.g (Ogive.Three.score W.a.2 W.t W.s k d r) = match eval W.g (Ogive.Three.enter d L P r).run with
    | none => (none, k.setList d none)
    | some (n, kit, coin, d₂, e, done) => if 1 ≤ n ∧ done + n ≤ L.places.length ∧ P.more.next ≤ kit ∧ kit + n ≤ P.more.count then
      let st := made W L P d coin done n kit; let e' := W.g (.inr (.inl (.stage e n kit (st.places.map (·.2.2.ctilde)))))
      (some (st.o P.p + eval W.g (veils L.pid P d₂ st.places kit P.p), eval W.g (veils L.pid P d₂ st.places kit (P.p + 2)),
          Ogive.Three.tables st.places.length P.p st.o (eval W.g (pieces L.pid P st))
            (eval W.g (Ogive.Three.own P.p fun u => stream L.pid P.S u (.stage e')))),
        (k.setPool L.pid { P with more.next := kit + st.places.length }).setList d
          (some { L with more := ⟨W.g (.inr (.inl (.asked L.more.pb r))), .scored coin d₂ e' (done + n) st⟩ }))
      else (none, k.setList d none) := by
  simp only [Ogive.Three.score, ev_orElse, eval_optionBind, ev_need, hL, hP, Option.bind_some]
  rcases eval W.g (Ogive.Three.enter d L P r).run with _ | ⟨n, kit, coin, d₂, e, done⟩
  · rfl
  simp only [Option.bind_some, eval_optionBind, ev_test, ev_up]
  split
  · simp only [Option.bind_some, Option.elim_some, eval_bind, eval_pure, ev_H]
    rfl
  · rfl
theorem ok_then {α β : Type} (v : α) (f : α → Step β) : (Except.ok v >>= f : Step β) = f v := rfl
theorem pure_is {α : Type} (v : α) : (pure v : Step α) = .ok v := rfl
theorem bare_kits (a : Pool) (F : ℕ → Kit → Kit) : (a.kits.mapIdx F).map (fun _ => (default : Kit)) = a.kits.map fun _ => default :=
  List.ext_getElem (by simp) fun _ _ _ => by simp
theorem bare_enter [Shake] (φ G) (a : Pool) (l : Listing) (n kit : ℕ) :
    { bareP a with counter := kit + (enter φ G a l n kit).2.stage.places.length } = bareP (enter φ G a l n kit).1 := by
  simp only [bareP, enter, List.length_map, bare_kits]
end Scores

set_option maxRecDepth 4000 in
theorem Three.same_score (b : Bytes) : Three.Same (.score b) := fun Y K g a x fit drawn s n σ i R hi => by
  letI := shake g
  have H := R.holds i hi
  have T := R.tidy i
  intro z y
  have ey : y = said ((s.keepers i).score (K.φ g 0) b) := rfl
  have ez : z = eval g ((Three.after a n.t i (bare (s.keepers i)) (.score b)).serve (Three.handler a x) σ) := by rw [← R.notes]; rfl
  suffices h : z.1.1 = y.1 ∧ z.1.2 = bare y.2 ∧ ∃ k, Holds R.world i y.2 k ∧ (z.2 = σ ∧ k = σ.keepers i ∨
      z.2 = { σ with keepers := update σ.keepers i k }) by
    obtain ⟨h1, h2, k, h3, ⟨h4, rfl⟩ | h4⟩ := h
    · exact ⟨h1, h4 ▸ R.still _ h2 h3⟩
    · exact ⟨h1, h4 ▸ R.at _ h2 h3⟩
  rw [ez, ey, Three.after, Keeper.score]
  clear ez ey z y
  rcases onList_bare (s.keepers i) b with ⟨w, e1, e2⟩ | ⟨l, rest, len, perm, sub, -, -, e1, e2⟩
  · rw [e1, e2]; exact ⟨rfl, rfl, _, H, .inl ⟨rfl, rfl⟩⟩
  rw [e1, e2]
  set left : Keeper := { s.keepers i with lists := rest } with eleft
  have Hl : Holds R.world i left (σ.keepers i) := H.sub (fun _ m => m) (fun _ m => m) sub.subset
  obtain ⟨d, L, P, hd, hid, hL, has, mu, lmu, lp, att, set, more⟩ := H.lists l (perm.symm.subset List.mem_cons_self)
  obtain ⟨q, hq⟩ := has.found
  have hq' : left.pool l.pool = .ok q := hq
  have ha : PoolIs R.world i left.pools[q]! L.pid P := has.at T.pools hq
  have hg : left.s.g = Y.group a n.t := H.signer.1
  have hφ : Reads (K.φ g 0) 0 g := K.reads g 0 drawn
  simp only [bare_pool, show (bareL l).pool = l.pool from rfl, hq', show (bareL l).last = l.last from rfl, hg,
    show (bareL l).stage.places = l.stage.places from rfl, show (bareL l).d1 = bits d from hd, hashOf_bits, ok_then]
  have refuse {w} (e : (need (19 ≤ b.length) .malformed >>= fun _ => need ((Y.group a n.t).τ.form = .three ∧ l.last ≠ .released) .refused >>= fun _ =>
      l.reopen (K.φ g 0) (Y.group a n.t) left.pools[q]! (b.drop 19)) = .error w) {α : Type} (f : Listing → Step α) :
      (need (19 ≤ b.length) .malformed >>= fun _ => need ((Y.group a n.t).τ.form = .three ∧ l.last ≠ .released) .refused >>= fun _ =>
        l.reopen (K.φ g 0) (Y.group a n.t) left.pools[q]! (b.drop 19) >>= f) = .error w := by
    have := congrArg (· >>= f) e
    simp only [LawfulMonad.bind_assoc] at this
    exact this
  by_cases live : l.last = .released
  · have : ∃ w, (need (19 ≤ b.length) .malformed >>= fun _ => need ((Y.group a n.t).τ.form = .three ∧ l.last ≠ .released) .refused >>= fun _ =>
        l.reopen (K.φ g 0) (Y.group a n.t) left.pools[q]! (b.drop 19)) = .error w := by
      rw [need_neg (p := _ ∧ l.last ≠ .released) fun c => c.2 live]
      by_cases c : 19 ≤ b.length
      exacts [⟨_, by rw [need_pos c]; rfl⟩, ⟨_, by rw [need_neg c]; rfl⟩]
    obtain ⟨w, e⟩ := this
    rw [refuse e, need_neg (not_not.2 live)]
    exact ⟨rfl, rfl, _, Hl, .inl ⟨rfl, rfl⟩⟩
  rw [need_pos live, ok_then]
  cases er : anyOf fun r : Ogive.Request Y.Γ => Asks 0 l.stage.places.length r (b.drop 16) ∧ (r matches .first .. ↔ l.last = .listed) with
  | none =>
    have : ∃ w, (need (19 ≤ b.length) .malformed >>= fun _ => need ((Y.group a n.t).τ.form = .three ∧ l.last ≠ .released) .refused >>= fun _ =>
        l.reopen (K.φ g 0) (Y.group a n.t) left.pools[q]! (b.drop 19)) = .error w := by
      by_cases c : 19 ≤ b.length
      swap; · exact ⟨_, by rw [need_neg c]; rfl⟩
      rw [need_pos c, need_pos (p := (Y.group a n.t).τ.form = .three ∧ _) ⟨rfl, live⟩, ok_then, ok_then]
      cases e : l.reopen (K.φ g 0) (Y.group a n.t) left.pools[q]! (b.drop 19) with
      | error w => exact ⟨w, rfl⟩
      | ok l' => obtain ⟨r, hr⟩ := asks_of more rfl c live e; exact absurd hr (anyOf_none.1 er r)
    obtain ⟨w, e⟩ := this
    rw [refuse e]
    exact ⟨rfl, rfl, _, Hl, .inl ⟨rfl, rfl⟩⟩
  | some r =>
  obtain ⟨hr, kind⟩ := anyOf_spec er
  obtain ⟨all, hk, ht⟩ := R.keyed hq
  obtain ⟨long, re⟩ := reopen_same (W := R.world) hφ ha more hd kind hr live
  have mv : eval g ((Three.move (.score i d r)).serve (Three.handler a x) σ) = (fun z => (z.1, { σ with keepers := update σ.keepers i z.2 }))
      (eval R.world.g (Ogive.Three.score R.world.a.2 R.world.t R.world.s (σ.keepers i) d r)) := by
    have e : all = R.world.s := by simp [hk]
    rw [Three.ev_move, Ogive.Three.answer]
    conv_lhs => rw [hk, Option.elim_some, Three.ev_at, ← ht, e]
  rw [ev_score (W := R.world) hL has.1] at mv
  have gone : Holds R.world i left ((σ.keepers i).setList d none) := H.setList T perm hid none
  rw [need_pos long, need_pos (p := (Y.group a n.t).τ.form = .three ∧ _) ⟨rfl, live⟩]
  simp only [must, ok_then, pure_is, unless_ok, onPass_ok]
  rw [show hashOf (bareL l).d1 = d from (congrArg hashOf hd).trans (hashOf_bits d), show (bareL l).last = l.last from rfl,
    show (bareL l).coin = l.coin from rfl]
  revert mv re
  rcases eval R.world.g (Ogive.Three.enter d L P r).run with _ | ⟨m, kit, coin, d₂, e, done⟩
  · rintro ⟨w, re⟩ mv
    rw [ev_onReply_none g _ _ _ mv, show l.reopen (K.φ g 0) (Y.group a n.t) _ _ = _ from re]
    exact ⟨rfl, rfl, _, gone, .inr rfl⟩
  rintro ⟨n1, n2, n3, rfl, pb, called, cb, re⟩ mv
  rw [show l.reopen (K.φ g 0) (Y.group a n.t) _ _ = _ from re, ok_then, n1, n2]
  obtain ⟨-, -, k1, -, k3, -⟩ := id ha.more
  dsimp only at mv
  simp only [att.length_eq, k1, k3]
  split at mv
  swap
  · rw [ev_onReply_none g _ _ _ mv, need_neg ‹_›]
    exact ⟨rfl, rfl, _, gone, .inr rfl⟩
  rename_i t
  have ask : asked (K.φ g 0) l.stage.pb b = bits (g (.inr (.inl (.asked L.more.pb r)))) := by
    rw [pb, ← List.take_append_drop 16 b]
    exact hφ.1 (.asked L.more.pb r) _ _ _ (places_le more) (by simp; omega) (by simpa using hr)
  obtain ⟨p1, p2, p3, p4⟩ := entered (W := R.world) (l := { l with
      opened := bits d₂, coin := joined coin, stage := { l.stage with d := bits e, pb := asked (K.φ g 0) l.stage.pb b } }) (d₂ := d₂) (e := e)
    rfl hφ ha att set mu lp hd rfl rfl rfl ask called ⟨more.1, more.2.1⟩ t.2.1 t.2.2.1 t.2.2.2
  have hw : l.attempts.map (·.w) = L.places.map (·.w) := by
    rw [← List.forall₂_eq_eq_eq, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    exact att.imp fun _ _ ⟨_, h⟩ => h.2.2.2.2.2.1
  have fd (u) : eval g ((found a.2 n.t (bareL l) coin m).serve (Three.handler a x) u) =
      ((made R.world L P d coin l.done m kit).places.map (·.1), u) := by
    rw [ev_found g (Three.answers a x), show (bareL l).d1 = bits d from hd, hashOf_bits]
    exact congrArg (·, u) (found_places (l := bareL l) n.t mu (by rw [← hw]; simp [bareL, bareA, Function.comp_def]) a.2 l.done m)
  rw [ev_onReply_some g _ _ _ mv, need_pos t, cb, anyOf_joined, ev_bind, fd]
  simp only [ev_pure, said, unless_ok, ok_then, pure_is, Except.toOption, List.length_map]
  dsimp only at p1 p2 p3 p4
  refine ⟨congrArg some p4.symm, ?_, _, ?_, .inr rfl⟩
  · refine congrArg₂ (fun p l => ({ bare left with pools := p, lists := l } : Keeper)) ?_ ?_
    · rw [List.map_set, bare_at]
      refine congrArg (List.set _ q) ?_
      rw [← List.length_map (·.1), ← p3]
      exact bare_enter ..
    · rw [List.map_append, List.map_singleton, ← p3, ← called]
      rfl
  · have al : Alike P _ := ⟨rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨has', carry⟩ := Carry.set (keep := fun _ => True) (K' := { left with pools := left.pools.set q _ })
      (k' := ((σ.keepers i).setPool L.pid _).setList d _) T.pools has hq rfl rfl p1 al
    exact (((H.setPool T.pools has hq p1 al).sub (fun _ m => m) (fun _ m => m) sub.subset).staleList
      (fun y hy => hid ▸ T.apart perm y hy) _).snocList
      ⟨d, _, _, hd, hid, update_self .., has', mu, lmu, lp, att.imp fun _ _ h => h.carry carry trivial, set, p2⟩
end Refine.Ogive.Play
