import Sylvanite.Witness.TokDesk.TieDefs
/-! One action on both sides. -/
open Aeneas Aeneas.Std ENNReal sylvanite_tokens
namespace Sylvanite.Tok.Desk.Weak
open Final hiding Bytes
open Final.Model Final.Scheme Impl Impl.Tok Impl.Tok.Cl Engine Gate Tok.Ind Sylvanite.Ind Tok.Client Function

variable {mac hm} {w : St L} {s : Seat L} {a : Whole} {σ : Ind.Notes} {k : Kernel} {b : Busy}

private theorem look_up (l : List Bytes) (x) : (l.map fun r => (r, r)).lookup x = if x ∈ l then some x else none := by
  induction l with
  | nil => rfl
  | cons y l ih => by_cases e : x = y <;> simp [List.lookup_cons, e, ih, beq_false_of_ne]

private theorem fail_eq : Ind.plain failed = erE (.failed (.oprf 0)) := rfl

theorem performs {r} (rp : Rep s.todo r) (ev fault now) (sa : Same (w.users s.owner) a) (sh : Shares w σ k)
    (wo : WO ((w.users s.owner).stock s.shelf).held) (bs : b.swap = writes (erA s.todo)) (bo : b.opened = s.opened) (be : Ind.entry b.pos = Ind.entry (erP s.pos))
    (hit : ∀ x y, s.todo = .swapW x y → erW x = erW ((w.users s.owner).stock s.shelf) → x = (w.users s.owner).stock s.shelf) :
    let o := perform {} w s (event ev) fault now
    Did w s fault o.1 o.2.1 o.2.2 ∧ ∃ a' σ' k', flat (core toyX false (Z mac hm).r) (Ind.perform (M := M₀) K toyShort mac s.shelf a b ev fault σ r) k =
      pure ((erE o.1, a', { b with opened := o.2.2.opened }, σ'), k') ∧ Same (o.2.1.users s.owner) a' ∧ Shares o.2.1 σ' k' ∧
        a'.seats = a.seats ∧ a'.no = a.no := by
  obtain ⟨pos, todo, swap, began, asked, drawn, opened⟩ := b
  obtain ⟨owner, op, site, started, dead, holds, dr, shelf, bg, last, version, till, stage, mem, p, act, op'⟩ := s
  dsimp only at *
  subst bs bo
  have same {e : Evt} (d : drawnBy e = []) (n : ∀ x y, act = .swapW x y → e ≠ .flag true)
      (rd : ∀ x y, e = .wallet x y → x = (w.users owner).stock shelf) (ky : (∀ r x y, act ≠ .swap r x y) ∨ fault = some false ∨ ∃ r x y, act = .swap r x y ∧ (w.users owner).records r ≠ x)
      (w' : St L) (h : w' = { w with keys := w'.keys, sessions := w'.sessions, rejected := w'.rejected }) (o') (f' : Fits' opened o' act e) :
      Did w ⟨owner, op, site, started, dead, holds, dr, shelf, bg, last, version, till, stage, mem, p, act, opened⟩ fault e w'
        ⟨owner, op, site, started, dead, holds, dr, shelf, bg, last, version, till, stage, mem, p, act, o'⟩ := by
    rw [h]
    refine ⟨rfl, f', ⟨rfl, rfl, rfl, rfl, rfl⟩, fun _ _ => rfl, ⟨rfl, rfl, rfl⟩, by simp [d], .inl ⟨rfl, n⟩, rd, ?_⟩
    dsimp only; split
    · rcases ky with q | q | ⟨_, _, _, q, z⟩
      exacts [(q _ _ _ rfl).elim, by simp [q], by cases q; simp [z]]
    · rfl
  have nw (x y) : event ev ≠ .wallet x y := fun q => by have := flat_event ev; rw [q] at this; exact this
  have nd : drawnBy (event ev) = [] := by cases ev <;> rfl
  have rc (r : U8) (o : Outer r) : (if r = 0#u8 then a.dir else if r = 1#u8 then a.key else a.count) = (w.users owner).records r.val := by
    rcases o with rfl | rfl | rfl
    exacts [sa.dir, sa.key, sa.count]
  cases rp
  case list =>
    exact ⟨same nd nofun (fun _ _ q => (nw _ _ q).elim) (.inl nofun) w rfl _ ⟨rfl, flat_event ev⟩, a, _, k,
      by simp only [Ind.perform, perform, plain_event]; exact Ind.flat_pure' .., sa, by exact ⟨sh.1, sh.2, sh.3, sh.4, sh.5, sh.6, sh.7⟩, rfl, rfl⟩
  case get | post | header | count | fail =>
    exact ⟨same nd nofun (fun _ _ q => (nw _ _ q).elim) (.inl nofun) w rfl _ ⟨rfl, flat_event ev⟩, a, σ, k,
      by simp [Ind.perform, perform, writes, erA, Action.map, outer, plain_event], sa, sh, rfl, rfl⟩
  case read r o =>
    have n : r ≠ 2#u8 := by rcases o with rfl | rfl | rfl <;> decide
    refine ⟨?_, a, σ, k, ?_, sa, sh, rfl, rfl⟩
    · simp only [perform]
      split
      · exact same rfl nofun (fun _ _ q => by cases q) (.inl nofun) w rfl _ ⟨rfl, er nofun⟩
      · exact same rfl nofun (fun _ _ q => by cases q) (.inl nofun) w rfl _ ⟨rfl, sa.small _⟩
    · simp only [Ind.perform, perform, writes, erA, Action.map, outer, access, machine.Action.Read.injEq, n, if_false, rc r o, Ind.flat_pure']
      split
      · rfl
      · rw [of_small (sa.small _)]; rfl
  case readW =>
    refine ⟨?_, a, σ, k, ?_, sa, sh, rfl, rfl⟩
    · simp only [perform]
      split
      · exact same rfl nofun (fun _ _ q => by cases q) (.inl nofun) w rfl _ (.inl rfl)
      · exact same rfl nofun (by rintro _ _ ⟨⟩; rfl) (.inl nofun) w rfl _ (.inr ⟨_, rfl, wo⟩)
    · simp only [Ind.perform, perform, if_true, Ind.flat_pure', sa.stock, Bool.false_eq_true, false_and, or_false]
      split <;> rfl
  case random m n e l =>
    simp only [Ind.perform, perform, Ind.flat_pure']
    split
    · exact ⟨same rfl nofun (fun _ _ q => by cases q) (.inl nofun) w rfl _ ⟨rfl, .inl rfl⟩, a, σ, k, rfl, sa, sh, rfl, rfl⟩
    · refine ⟨⟨rfl, ⟨rfl, .inr ⟨_, rfl, by simp⟩⟩, ⟨rfl, rfl, rfl, rfl, rfl⟩, fun _ _ => rfl, ⟨rfl, rfl, rfl⟩,
        ⟨by simp [drawnBy, List.range'_eq_map_range], by simp [drawnBy], by simpa [drawnBy] using l⟩, .inl ⟨rfl, nofun⟩, fun _ _ q => (by cases q), ?_⟩,
        a, σ, k, ?_, sa, ⟨sh.1, sh.2, sh.3, sh.4, sh.5, sh.6, sh.7⟩, rfl, rfl⟩
      · dsimp only; split <;> first | rfl | contradiction
      · simp [erE, Event.map, e, Function.comp_def]
  case validate u v =>
    simp only [Ind.perform, perform, Ind.flat_bind, Ind.flat_call, Sylvanite.Ind.core, Option.mem_def, Option.some.injEq, forall_eq', ← vV_eq]
    split <;> rename_i q
    · refine ⟨same rfl nofun (fun _ _ q => by cases q) (.inl nofun) _ rfl _ ⟨rfl, sm_vV _⟩, a, { σ with valid := σ.valid ++ [vV u] },
        { k with keys := k.keys ++ [(vV u, vV u)] }, ?_, sa, ⟨sh.1, sh.2, sh.3, sh.4, by simp [sh.keys], sh.6, sh.7⟩, rfl, rfl⟩
      simp [toyShort, q.1, erE, Event.map, -vV_eq, of_small (sm_vV u)]
    · exact ⟨same rfl nofun (fun _ _ q => by cases q) (.inl nofun) w rfl _ ⟨rfl, er0⟩, a, σ, k, by simp [fail_eq], sa, sh, rfl, rfl⟩
  case blind xs =>
    by_cases ft : fault.isSome = true
    · simp only [Ind.perform, perform, if_pos ft]
      exact ⟨same rfl nofun (fun _ _ q => by cases q) (.inl nofun) w rfl _ (.inl rfl), a, σ, k, rfl, sa, sh, rfl, rfl⟩
    obtain ⟨ok', e₂⟩ : ∃ ok : Bool, ((Ind.entry pos).bind (k.keys.lookup ·)).isSome = ok := ⟨_, rfl⟩
    have e₀ : perform {} w ⟨owner, op, site, started, dead, holds, dr, shelf, bg, last, version, till, stage, mem, p, .blind xs [], opened⟩ (event ev) fault now =
        (if ok' then .bytes [] else .failed (.oprf 0), { w with sessions := w.sessions ++ [if ok' then some (K.outputs, true) else none] },
          ⟨owner, op, site, started, dead, holds, dr, shelf, bg, last, version, till, stage, mem, p, .blind xs [], opened ++ [w.sessions.length]⟩) := by
      rw [← e₂, be, sh.keys]
      simp only [perform, if_neg ft]
      cases p <;> first | rfl | skip
      rename_i e _ _
      by_cases m : e.key ∈ w.keys <;> simp [erP, At.map, Ind.entry, look_up, m]
    simp only [e₀, Ind.perform, if_neg ft]
    have rq : ∀ j, update σ.reqs σ.starts [] j = [] := fun j => by by_cases q : j = σ.starts <;> simp [q, sh.reqs]
    cases ok'
    · refine ⟨same rfl nofun (fun _ _ q => by cases q) (.inl nofun) _ rfl _ (.inl rfl), a, { σ with starts := σ.starts + 1, reqs := update σ.reqs σ.starts [] },
        { k with sessions := k.sessions ++ [none] }, ?_, sa, ⟨sh.1, sh.2, by simp [sh.starts], rq, sh.5, by simp [sh.sessions], sh.7⟩, rfl, rfl⟩
      simp only [Ind.flat_map, Ind.flat_call, Sylvanite.Ind.core, Option.not_isSome_iff_eq_none.1 (e₂ ▸ Bool.false_ne_true), sh.starts]
      rfl
    · obtain ⟨ck, e₃⟩ := Option.isSome_iff_exists.1 e₂
      refine ⟨same rfl nofun (fun _ _ q => by cases q) (.inl nofun) _ rfl _ (.inr ⟨rfl, _, rfl⟩), a, { σ with starts := σ.starts + 1, reqs := update σ.reqs σ.starts [] },
        { k with sessions := k.sessions ++ [some (K.outputs, true)] }, ?_, sa, ⟨sh.1, sh.2, by simp [sh.starts], rq, sh.5, by simp [sh.sessions], sh.7⟩, rfl, rfl⟩
      simp only [Ind.flat_map, Ind.flat_call, Sylvanite.Ind.core, e₃, sh.starts, map_pure, Option.map_some, of_small (sm (x := []) (by simp)), List.length_replicate]
      rfl
  case finalize u =>
    have bad (o') : Did w ⟨owner, op, site, started, dead, holds, dr, shelf, bg, last, version, till, stage, mem, p, .finalize (vV u), opened⟩ fault
        (.failed (.oprf 0)) w ⟨owner, op, site, started, dead, holds, dr, shelf, bg, last, version, till, stage, mem, p, .finalize (vV u), o'⟩ :=
      same rfl nofun (fun _ _ q => by cases q) (.inl nofun) w rfl _ er0
    rcases opened with _ | ⟨j, rest⟩
    · exact ⟨bad _, a, σ, k, rfl, sa, sh, rfl, rfl⟩
    have lm : ((Z mac hm).r ≤ (w.rejected : ℕ∞)) ↔ 7200 ≤ w.rejected := Nat.cast_le
    simp only [Ind.perform, perform, Ind.flat_map, Ind.flat_call, Sylvanite.Ind.core, sh.sessions, sh.rejected, lm, ← vV_eq]
    rcases w.sessions[j]? with _ | _ | ⟨n, fr⟩
    · exact ⟨bad _, a, σ, k, rfl, sa, sh, rfl, rfl⟩
    · exact ⟨bad _, a, σ, k, rfl, sa, sh, rfl, rfl⟩
    dsimp only
    split
    · exact ⟨bad _, a, σ, k, rfl, sa, sh, rfl, rfl⟩
    by_cases q : fr = true ∧ (vV u).head? = some 0
    · simp only [if_pos q]
      exact ⟨same rfl nofun (fun _ _ q => by cases q) (.inl nofun) _ rfl _ trivial, a, σ, ⟨k.keys, w.sessions.set j (some (n, false)), w.rejected + 0⟩,
        by simp [erE, Event.map], sa, ⟨sh.1, sh.2, by simp [sh.starts], sh.4, sh.5, rfl, rfl⟩, rfl, rfl⟩
    · simp only [if_neg q]
      exact ⟨same rfl nofun (fun _ _ q => by cases q) (.inl nofun) _ rfl _ er0, a, σ, ⟨k.keys, w.sessions.set j (some (n, false)), w.rejected + 1⟩,
        by simp [fail_eq], sa, ⟨sh.1, sh.2, by simp [sh.starts], sh.4, sh.5, rfl, rfl⟩, rfl, rfl⟩
  case swapW x y =>
    have iff : erW x = a.stock shelf ↔ x = (w.users owner).stock shelf := by
      rw [sa.stock]; exact ⟨hit _ _ rfl, congrArg _⟩
    have ev' : Flat (if fault.isSome then .failed .store else .flag (x = (w.users owner).stock shelf)) := by split; exacts [er nofun, trivial]
    have dr' : drawnBy (if fault.isSome then .failed .store else .flag (x = (w.users owner).stock shelf)) = [] := by split <;> rfl
    have er' : (if fault.isSome then .failed .store else .flag (x = (w.users owner).stock shelf) : Ev) =
        erE (if fault.isSome then .failed .store else .flag (x = (w.users owner).stock shelf)) := by split <;> rfl
    simp only [Ind.perform, perform, writes, erA, Action.map, reduceCtorEq, if_false, Ind.flat_pure', iff]
    by_cases q : x = (w.users owner).stock shelf ∧ fault ≠ some false <;> [simp only [if_pos q]; simp only [if_neg q]]
    · refine ⟨⟨rfl, ⟨rfl, ev'⟩, ⟨rfl, rfl, rfl, rfl, rfl⟩, fun n e => update_of_ne e .., by simp [St.store], by simp [dr', St.store],
        .inr ⟨y, by rw [q.1], by simp [St.store]⟩, by split <;> (intro _ _ q; cases q), ?_⟩, { a with stock := update a.stock shelf (erW y) }, σ, k, by rw [er']; rfl, ?_, ⟨sh.1, sh.2, sh.3, sh.4, sh.5, sh.6, sh.7⟩, rfl, rfl⟩
      · dsimp only; split <;> first | contradiction | simp [St.store]
      · simp only [St.store, update_self]
        exact ⟨sa.1, sa.2, sa.3, fun j => by by_cases e : j = shelf <;> simp [e, sa.stock, erW], sa.5, sa.6⟩
    · refine ⟨same dr' ?_ (by split <;> (intro _ _ q; cases q)) (.inl nofun) w rfl _ ⟨rfl, ev'⟩, a, σ, k, by rw [er'], sa, sh, rfl, rfl⟩
      rintro _ _ - e
      rcases fault with _ | _ <;> simp at e q
      exact q e
  case swap r u v o =>
    let up := update (fun j : U8 => if j = 0#u8 then a.dir else if j = 1#u8 then a.key else a.count) r
    have ev' : Flat (if fault.isSome then .failed .store else .flag ((w.users owner).records r.val = vV u)) := by split; exacts [er nofun, trivial]
    have dr' : drawnBy (if fault.isSome then .failed .store else .flag ((w.users owner).records r.val = vV u)) = [] := by split <;> rfl
    have er' : Ind.plain (if fault.isSome then .Failed .Store else .Flag ((w.users owner).records r.val = vV u)) =
        erE (if fault.isSome then .failed .store else .flag ((w.users owner).records r.val = vV u)) := by split <;> rfl
    simp only [Ind.perform, perform, writes, erA, Action.map, reduceCtorEq, if_false, Ind.flat_pure', outer, access, rc r o, ← vV_eq, Prod.map, id]
    by_cases q : (w.users owner).records r.val = vV u ∧ fault ≠ some false <;> [simp only [if_pos q]; simp only [if_neg q]]
    · refine ⟨⟨rfl, ⟨rfl, ev'⟩, ⟨rfl, rfl, rfl, rfl, rfl⟩, fun n e => update_of_ne e .., by simp [St.store], by simp [dr', St.store, -vV_eq],
        .inl ⟨by simp [St.store], nofun⟩, by split <;> (intro _ _ q; cases q), ?_⟩, { a with dir := up (vV v) 0#u8, key := up (vV v) 1#u8, count := up (vV v) 3#u8 }, σ, k, by rw [← er'], ?_, ⟨sh.1, sh.2, sh.3, sh.4, sh.5, sh.6, sh.7⟩, rfl, rfl⟩
      · simp only [St.store, update_self]
        cases p <;> simp only [if_pos q]
      · simp only [St.store, update_self]
        refine ⟨?_, ?_, ?_, sa.4, fun j => ?_, sa.6⟩
        iterate 3 rcases id o with rfl | rfl | rfl <;> simp [up, sa.dir, sa.key, sa.count]
        by_cases e : j = r.val
        exacts [by simpa [e] using sm_vV v, by simpa [e] using sa.small j]
    · refine ⟨same dr' nofun (by split <;> (intro _ _ q; cases q)) (.inr ?_) w rfl _ ⟨rfl, ev'⟩, { a with dir := up ((w.users owner).records r.val) 0#u8, key := up ((w.users owner).records r.val) 1#u8, count := up ((w.users owner).records r.val) 3#u8 }, σ, k, by rw [← er'], ?_, sh, rfl, rfl⟩
      · by_cases e : fault = some false
        exacts [.inl e, .inr ⟨_, _, _, rfl, fun z => q ⟨z, e⟩⟩]
      · refine ⟨?_, ?_, ?_, sa.4, sa.5, sa.6⟩ <;> rcases o with rfl | rfl | rfl <;> simp [up, sa.dir, sa.key, sa.count]

end Sylvanite.Tok.Desk.Weak
