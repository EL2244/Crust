import Sylvanite.Proof.Math.Uc.QMixBookStep
/-! Sessions in the middle game and in the ideal world. -/
set_option linter.unusedSectionVars false
namespace Sylvanite.Final.Uc.Mix
open Quantum Model
open Sylvanite.Comp hiding pure
variable {Q O : Type} {R : Q → Type} {Leak α β γ δ : Type} [DecidableEq Q] {S : Scheme Q R Leak}
  [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] {M : Reg Q} {W : World Q R O} {D : Dummy S}
  {Y : Engine M W Leak} {τ : Type} {h h' : Handler W τ} {Nm : Point → Prop}
  {Len : D.St → ℕ → Prop} {Used : D.St → Prop} {made : List (Scheme.Given Leak)} {u : ℕ}
  {s : Mid D} {a : Fn} {b : State D} {f : Fn} {t : Y.σ}

theorem forall₂_join {ι κ : Type} {p : Option ι → Option κ → Prop} {l l'} (h : List.Forall₂ p l l')
    (h0 : p none none) (k : ℕ) : p l[k]?.join l'[k]?.join := by
  induction h generalizing k with
  | nil => exact h0
  | cons e _ ih => cases k; exacts [e, ih _]

theorem settle_eq (c : Fn) (pre v) (e : Session) (resp ls) : c.settle pre v e resp ls =
    (if (c.owner e.ref).any fun i => ((i, e.tag, e.req), resp) ∈ c.answers
      then some (e.inputs.map fun _ => none) else ls).bind fun g =>
    if g.length = e.inputs.length ∧ (v → g.all (· = none)) then
      ((c.owner e.ref).elim (some c) fun i => if c.served pre i e.tag (pre e.req) then some c else
        c.spend i e.tag (g.count none)).map (g.map (c.index e.ref), ·) else none := by
  have key : ∀ g : List (Option Bytes), (do
      guard (g.length = e.inputs.length ∧ (v → g.all (· = none)))
      let x ← match c.owner e.ref with
        | some i => if c.served pre i e.tag (pre e.req) then c else c.spend i e.tag (g.count none)
        | none => c
      pure (g.map (c.index e.ref), x) : Option _) =
      if g.length = e.inputs.length ∧ (v → g.all (· = none)) then
      ((c.owner e.ref).elim (some c) fun i => if c.served pre i e.tag (pre e.req) then some c else
        c.spend i e.tag (g.count none)).map (g.map (c.index e.ref), ·) else none := fun g => by
    by_cases p : g.length = e.inputs.length ∧ (v → g.all (· = none))
    · rw [if_pos p, guard, if_pos p]
      cases c.owner e.ref with
      | none => rfl
      | some i =>
        dsimp only [Option.elim]; split
        · rfl
        · cases c.spend i e.tag (g.count none) <;> rfl
    · rw [if_neg p, guard, if_neg p]; rfl
  unfold Fn.settle
  dsimp only
  split
  · exact key _
  · cases ls; exacts [rfl, key _]

variable (r : Rel Len Used made s a b f)
include r

theorem Rel.add {x y as bs n pa fl ak} (has : ∀ (i : ℕ) e, a.sessions[i]? = some e → as[i]? = some e)
    (hb : ∀ j ≠ s.sessions.length, List.lookup j bs = b.sessions.lookup j)
    (hx : SessRel Len Used made s.live as bs s.sessions.length x y) (hn : n = as.length)
    (new : ∀ i, x = some (.inl i) → i = a.sessions.length)
    (onto : ∀ (i : ℕ) e, as[i]? = some (some e) → a.sessions[i]? = some (some e) ∨ x = some (.inl i)) :
    Rel Len Used made
      { s with sessions := s.sessions ++ [x], starts := n, patch := pa, flags := fl, asked := ak }
      { a with sessions := as } { b with sessions := bs, starts := n, patch := pa }
      { f with sessions := f.sessions ++ [y] } := by
  have lt : ∀ (j i : ℕ), s.sessions[j]? = some (some (.inl i)) → i < a.sessions.length := fun j i e =>
    let ⟨_, _, _, _, e, _⟩ := r.sess j _ e; (List.getElem?_eq_some_iff.1 e).1
  refine { r with
    starts := ⟨rfl, hn⟩, patch := rfl, len := by simp [r.len], sess := fun j z ej => ?_
    inj := fun j j' i e e' => ?_, onto := fun i e ei => ?_ }
  · rcases getElem?_snoc ej with ej | ⟨rfl, rfl⟩
    · obtain ⟨e, h1, h2⟩ := r.sess j z ej
      have := (List.getElem?_eq_some_iff.1 ej).1
      exact ⟨e, (List.getElem?_append_left (r.len ▸ this)).trans h1,
        h2.mono (fun _ => id) (fun i _ => has i _) (hb j this.ne)⟩
    · exact ⟨y, by simp [← r.len], hx⟩
  · rcases getElem?_snoc e with c | ⟨d, c⟩ <;> rcases getElem?_snoc e' with c' | ⟨d', c'⟩
    · exact r.inj _ _ _ c c'
    · exact absurd (new _ c'.symm) (lt _ _ c).ne
    · exact absurd (new _ c.symm) (lt _ _ c').ne
    · exact d.trans d'.symm
  · rcases onto i e ei with c | rfl
    · obtain ⟨j, ej⟩ := r.onto i e c
      exact ⟨j, (List.getElem?_append_left (List.getElem?_eq_some_iff.1 ej).1).trans ej⟩
    · exact ⟨s.sessions.length, by simp⟩

theorem Rel.closeOwn {j i : ℕ} {e : Session} (ej : s.sessions[j]? = some (some (.inl i)))
    (ef : f.sessions[j]? = some (some e)) :
    Rel Len Used made s { a with sessions := a.sessions.set i (some { e with isOpen := false }) } b
      { f with sessions := f.sessions.set j (some { e with isOpen := false }) } := by
  obtain ⟨_, h1, x, rfl, h2, h3, h4⟩ := r.sess j _ ej
  cases ef.symm.trans h1
  have hi := (List.getElem?_eq_some_iff.1 h2).1
  have hj := (List.getElem?_eq_some_iff.1 ef).1
  refine { r with
    starts := by simpa using r.starts, len := by simpa using r.len, sess := fun j' z e' => ?_
    onto := fun i' z e' => ?_ }
  · by_cases c : j = j'
    · subst c; cases ej.symm.trans e'
      exact ⟨_, List.getElem?_set_self hj, _, rfl, List.getElem?_set_self hi, h3, h4⟩
    · obtain ⟨y, g1, g2⟩ := r.sess j' z e'
      refine ⟨y, (List.getElem?_set_ne c).trans g1, g2.mono (fun _ => id) (fun i' d g => ?_) rfl⟩
      exact (List.getElem?_set_ne fun c' : i = i' => c (r.inj _ _ _ ej (c' ▸ d ▸ e'))).trans g
  · by_cases c : i = i'
    · exact ⟨j, c ▸ ej⟩
    · exact r.onto _ _ ((List.getElem?_set_ne c).symm.trans e')

theorem Rel.closeOther {j : ℕ} {e st st' o n fl} (ej : s.sessions[j]? = some (some (.inr (e, st))))
    (us : Used st') :
    Rel Len Used made { s with sessions := s.sessions.set j (some (.inr (e, st'))), rejected := n, flags := fl }
      a { b with sessions := (j, .inr st') :: b.sessions }
      { f with sessions := f.sessions.set j (some { ({ e with isOpen := o } : Session) with isOpen := false })
               rejected := n } := by
  obtain ⟨_, h1, _, rfl, h2, -⟩ := r.sess j _ ej
  have hj := (List.getElem?_eq_some_iff.1 ej).1
  have old : ∀ (j' i : ℕ), (s.sessions.set j (some (.inr (e, st'))))[j']? = some (some (.inl i)) ↔
      s.sessions[j']? = some (some (.inl i)) := fun j' i => by
    by_cases c : j = j'
    · subst c; simp [List.getElem?_set_self hj, ej]
    · rw [List.getElem?_set_ne c]
  refine { r with
    rejected := rfl, len := by simpa using r.len, sess := fun j' z e' => ?_
    inj := fun _ _ _ e e' => r.inj _ _ _ ((old ..).1 e) ((old ..).1 e')
    onto := fun i z e' => (r.onto i z e').imp fun _ => (old ..).2 }
  by_cases c : j = j'
  · subst c; cases (List.getElem?_set_self hj).symm.trans e'
    exact ⟨_, List.getElem?_set_self (r.len ▸ hj), false, rfl, h2, by simp, us⟩
  · obtain ⟨y, g1, g2⟩ := r.sess j' z ((List.getElem?_set_ne c).symm.trans e')
    exact ⟨y, (List.getElem?_set_ne c).trans g1, g2.mono (fun _ => id) (fun _ _ => id)
      (by simp [List.lookup_cons, beq_false_of_ne (Ne.symm c)])⟩

theorem Rel.settle {e : Session} (l : Live s.live e.ref) (pre v resp) {ls : Option (List (Option Bytes))}
    (hl : ∀ x ∈ ls, ∀ y ∈ x, Off Nm y) (hn : ∀ p i, Nm p → p.1 ≠ .own i) :
    (a.settle pre v e resp ls = none ∧ f.settle pre v e resp ls = none) ∨
    ∃ is tk, a.settle pre v e resp ls = some (is, { a with tickets := tk }) ∧
      f.settle pre v e resp ls = some (is, { f with tickets := tk }) ∧ ∀ x ∈ is, ∀ y, ¬ Nm (x, y) := by
  have ho := r.owner_live l
  obtain ⟨i, hi⟩ : ∃ i, a.owner e.ref = some i := Option.ne_none_iff_exists'.1 fun n =>
    List.idxOf?_eq_none_iff.1 n (r.mem_refs.1 (r.live_refs l))
  have sv : f.served pre i e.tag (pre e.req) = a.served pre i e.tag (pre e.req) := by
    simp only [Fn.served, r.answers]
  suffices this : ∀ p q, a.settle pre v e resp ls = p → f.settle pre v e resp ls = q → (p = none ∧ q = none) ∨
      ∃ is tk, p = some (is, { a with tickets := tk }) ∧ q = some (is, { f with tickets := tk }) ∧
        ∀ x ∈ is, ∀ y, ¬ Nm (x, y) from this _ _ rfl rfl
  intro p q hp hq
  rw [settle_eq, hi] at hp
  rw [settle_eq, ho, hi, ← r.answers] at hq
  generalize hg : (if (some i).any fun i => ((i, e.tag, e.req), resp) ∈ a.answers
    then some (e.inputs.map fun _ => none) else ls) = g at hp hq
  have hg' : ∀ x ∈ g, ∀ y ∈ x, Off Nm y := by
    subst hg; split
    · rintro _ ⟨⟩; simp [Off]
    · exact hl
  cases g with
  | none => exact .inl ⟨hp.symm, hq.symm⟩
  | some g =>
    let ix : Option Bytes → Index := fun y => y.elim (.own i) fun d => .other e.ref (some d)
    have m : ∀ c : Fn, c.owner e.ref = some i → g.map (c.index e.ref) = g.map ix := fun c hc =>
      List.map_congr_left fun y _ => by
        cases y
        · rw [Fn.index, hc]; rfl
        · rfl
    have own : ∀ x ∈ g.map ix, ∀ y, ¬ Nm (x, y) := fun x hx y => by
      obtain ⟨_ | d, hd, rfl⟩ := List.mem_map.1 hx
      exacts [fun n => hn _ i n rfl, hg' g rfl _ hd d rfl _ _]
    have ef : f = { f with tickets := a.tickets } := by rw [r.tickets]
    dsimp only [Option.bind_some, Option.elim, Fn.spend] at hp hq
    rw [m a hi] at hp
    rw [m f (ho.trans hi), sv, ← r.tickets] at hq
    simp only [show (i ∈ f.corrupt) = (i ∈ a.corrupt) by rw [r.corrupt]] at hq
    split_ifs at hp hq
    · exact .inr ⟨_, a.tickets, hp.symm, hq ▸ congrArg (fun x => some (_, x)) ef, own⟩
    · exact .inr ⟨_, a.tickets, hp.symm, hq ▸ congrArg (fun x => some (_, x)) ef, own⟩
    · exact .inl ⟨hp.symm, hq.symm⟩
    · exact .inr ⟨_, _, hp.symm, hq.symm, own⟩
    · exact .inl ⟨hp.symm, hq.symm⟩

variable (A : Apart Y Nm h h') (hD : Dummy.Sound D Len Used) {v : Bool} {lim : ℕ∞} {out}
include A hD

theorem step_start (k tag xs) : Joint h h' Eq (answer D Y v out made lim (.cli (.start k tag xs)) (s, t, a))
      (functionality S (simulator D Y u) v lim (.cli (.start k tag xs) : Call fun _ => False)
        (((some made, b), t), f)) (After Len Used made) := by
  have hk := forall₂_join r.fheld rfl k
  obtain ⟨bs, bn, rfl⟩ := r.shape
  dsimp only [answer, functionality]
  rcases e : s.held[k]?.join with _ | k' | ck <;> rw [e] at hk
  · have hk : f.held[k]?.join = none := hk
    simp only [hk]
    have := r.add (x := none) (y := none) (as := a.sessions) (bs := bs) (n := s.starts) (pa := s.patch)
      (fl := s.flags) (ak := s.asked) (fun _ _ => id) (fun _ _ => rfl) rfl r.starts.2 (fun _ => nofun) fun _ _ => .inl
    exact done this
  · obtain ⟨x, e1, e2, l⟩ := hk
    have e3 : a.held[k']?.join = some x := by rw [e2, e1]; rfl
    have e4 : s.starts = a.sessions.length := r.starts.2
    simp only [e1, fn, functionality, e3]
    rw [call_bind]
    simp only [front, e, low_map, bind_map_left, map_bind, map_pure, ← low_inner, e4]
    rw [e4]
    refine A.low (Ends.triv _) t r.corrupt r.tickets fun ⟨lk, req⟩ t tk _ => .pure fun _ _ e => ?_
    have r := r.tk tk
    have fr : Fn.fresh S.reqId { f with tickets := tk } x tag = Fn.fresh S.reqId { a with tickets := tk } x tag := by
      funext req
      simp only [Fn.fresh, r.started _ (r.live_refs l), r.owner_live l, Fn.served,
        show a.answers = f.answers from r.answers]
    simp only [fr]
    generalize Option.filter _ req = g
    refine .inr ⟨rfl, ⟨rfl, rfl, ?_⟩, e⟩
    exact r.add (x := g.map fun _ => .inl a.sessions.length) (y := g.map (⟨x, tag, ·, xs, true⟩))
      (as := a.sessions ++ [g.map (⟨x, tag, ·, xs, true⟩)])
      (bs := (f.sessions.length, .inl a.sessions.length) :: bs) (n := a.sessions.length + 1)
      (pa := s.patch) (fl := s.flags) (ak := s.asked)
      (fun i _ e => (List.getElem?_append_left (List.getElem?_eq_some_iff.1 e).1).trans e)
      (fun j c => by simp [List.lookup_cons, beq_false_of_ne (r.len ▸ c)])
      (by cases g; exacts [rfl, ⟨_, rfl, by simp, l, by simp [r.len]⟩]) (by simp)
      (by cases g <;> simp) fun i z ei => (getElem?_snoc ei).imp_right (by
        rintro ⟨rfl, c⟩; cases g; cases c; rfl)
  · obtain ⟨e1, n⟩ := hk
    simp only [e1]
    rw [call_bind]
    simp only [front, e]
    rw [low_map, bind_map_left, ← low_hashed, map_eq_pure_bind]
    refine A.low ((hD.start ..).through _) t r.corrupt r.tickets fun ⟨⟨lk, o⟩, P⟩ t tk ho =>
      .pure fun _ _ e => ?_
    have r := r.tk tk
    cases o with
    | none =>
      refine .inr ⟨rfl, ⟨rfl, rfl, ?_⟩, e⟩
      exact r.add (x := none) (y := none) (as := a.sessions) (bs := bs) (n := s.starts) (fun _ _ => id) (fun _ _ => rfl) rfl r.starts.2
        (by simp) fun _ _ => .inl
    | some o =>
      by_cases c : ∃ e st, some (.inr (e, st)) ∈ s.sessions ∧
          (e.ref, e.tag, S.reqId e.req) = (S.cref ck, tag, S.reqId o.1)
      · exact .inl (.inr (.inr (.inr (.inl (.inr ⟨o, rfl, c⟩)))))
      obtain ⟨h1, h2⟩ := ho o rfl
      rw [List.length_map] at h1
      have fr : Fn.fresh S.reqId { f with tickets := tk } (S.cref ck) tag o.1 := by
        simp only [Fn.fresh, r.owner_other n, Option.any_none, Bool.not_false, Bool.and_true,
          Bool.not_eq_true', Fn.started, List.any_eq_false, Option.any_eq_true, decide_eq_true_eq]
        rintro _ m ⟨z, rfl, hz⟩
        obtain ⟨j, ej⟩ := List.getElem?_of_mem m
        obtain ⟨x, ex, hx⟩ := r.back ej
        rcases x with _ | i | ⟨x, st⟩
        · cases hx
        · obtain ⟨_, ⟨⟩, -, l, -⟩ := hx
          exact n ((show z.ref = S.cref ck from (Prod.ext_iff.1 hz).1) ▸ r.live_refs l)
        · obtain ⟨_, ⟨⟩, -⟩ := hx
          exact c ⟨x, st, List.mem_of_getElem? ex, hz⟩
      simp only [Option.map_some, Option.filter_some, fr, h1, and_self, decide_true, if_true]
      refine .inr ⟨rfl, ⟨rfl, rfl, ?_⟩, e⟩
      exact r.add (x := some (.inr (⟨S.cref ck, tag, o.1, xs, true⟩, o.2)))
        (bs := (f.sessions.length, .inr o.2) :: bs) (as := a.sessions) (n := s.starts) (fun _ _ => id)
        (fun j c => by simp [List.lookup_cons, beq_false_of_ne (r.len ▸ c)])
        ⟨true, rfl, n, by simp [r.len], by simpa [h1] using h2⟩ r.starts.2 (by simp) fun _ _ => .inl

/-- An output is withheld or is the value at its point. -/
def OutReads (h h' : Handler W τ) (out : Y.σ → Site → W.M.Prog (Option O)) : Prop :=
  ∀ s p t, Lift (fun a b => a.1 = none ∨ (a.1 = some b.1 ∧ a.2 = b.2)) 0 ((out s p).run h t)
    ((read (W := W) (.other p.1 p.2.1, p.2.2)).run h' t)

omit r A hD in
theorem OutReads.list (o : OutReads h h' out) (ref tag) (l : List (Bytes × Option Bytes)) :
    Joint h h' Eq (l.mapM fun p => out t (ref, p.2, tag, p.1))
      (l.mapM fun p => W.bytes <$> read (W := W) (.other ref p.2, tag, p.1))
      fun x y w w' => none ∈ x ∨ (x.map (·.elim [] W.bytes) = y ∧ w = w') := by
  induction l with
  | nil => exact .pure fun _ _ e => .inr ⟨rfl, e⟩
  | cons p l ih =>
    simp only [List.mapM_cons, bind_map_left]
    refine .bind (Ψ := fun x y w w' => x = none ∨ (x = some y ∧ w = w')) (fun w _ e => e ▸ o _ _ w) ?_
    rintro x y w w' (rfl | ⟨rfl, rfl⟩)
    · refine .of_forall fun z hz _ _ => .inl ?_
      exact Ends.holds (P := (none ∈ ·)) (.bind' _ fun _ => .pure _ List.mem_cons_self) _ _ z hz
    · refine ih.bind (Θ := fun (x : List (Option O)) y w w' => none ∈ x ∨ (x.map (·.elim [] W.bytes) = y ∧ w = w'))
        (fun _ _ => .pure fun _ _ e => ?_) w w rfl
      exact e.imp (List.mem_cons_of_mem _) fun e => ⟨by simp [← e.1], e.2⟩

theorem step_finish (ho : OutReads h h' out) (j resp) :
    Joint h h' Eq (answer D Y v out made lim (.cli (.finish j resp)) (s, t, a))
      (functionality S (simulator D Y u) v lim (.cli (.finish j resp) : Call fun _ => False)
        (((some made, b), t), f)) (After Len Used made) := by
  obtain ⟨bs, bn, rfl⟩ := r.shape
  dsimp only [answer, functionality]
  rw [r.rejected]
  rcases e : s.sessions[j]? with _ | x
  · rw [List.getElem?_eq_none (r.len ▸ List.getElem?_eq_none_iff.1 e)]; exact done r
  obtain ⟨y, ey, hy⟩ := r.sess j x e
  rw [ey]
  rcases x with _ | i | ⟨x, st⟩
  · cases hy; exact done r
  · obtain ⟨z, rfl, e2, l, bl⟩ := hy
    simp only [Option.join_some]
    split
    · exact done r
    rw [call_bind]
    simp only [fn, functionality, e2, Option.join_some, top_le_iff, ENat.natCast_ne_top, if_false, front,
      show bs.lookup j = _ from bl, low_map, bind_map_left, map_bind, ← low_inner]
    refine A.low' (P := fun o => ∀ ls ∈ o.2, ∀ l ∈ ls, Off Nm l) t
      (by rw [inner, sim_ask]; exact A.finish i resp t) r.corrupt r.tickets fun ⟨lk, ls⟩ t tk hl => ?_
    have r := (r.tk tk).closeOwn e ey
    have no : ∀ {a f : Fn} {b} n, Rel Len Used made s a b f → Rel Len Used made { s with rejected := s.rejected + 1 }
        { a with rejected := n } b { f with rejected := f.rejected + 1 } := fun _ r =>
      { r with rejected := congrArg (· + 1) r.rejected }
    cases z.isOpen
    · exact done (no _ r)
    rcases r.settle l S.reqId v resp hl A.other with ⟨h1, h2⟩ | ⟨is, tk', h1, h2, h3⟩
    · simp only [if_true, h1, h2]; exact done (no _ r)
    · simp only [if_true, h1, h2, Functor.map_map]
      refine same A ?_ fun _ => done (r.tk tk')
      have : ∀ p ∈ is.zip z.inputs, ∀ y, ¬ Nm (p.1, y) := fun p m => h3 _ (List.of_mem_zip m).1
      generalize is.zip z.inputs = l at this
      induction l with
      | nil => exact .pure _ _
      | cons p l ih =>
        rw [List.mapM_cons]
        exact ((A.read (this p (.head _) _)).map _).bind (m := 0) fun _ =>
          (ih fun p m => this p (.tail _ m)).bind (m := 0) fun _ => .pure _ _
  · obtain ⟨o, rfl, n, bl, hs⟩ := hy
    simp only [Option.join_some]
    split
    · exact done r
    rw [call_bind]
    simp only [front, show bs.lookup j = _ from bl, low_map, bind_map_left, map_bind, ← low_hashed]
    refine A.low ((hD.finish ..).through _) t r.corrupt r.tickets fun ⟨⟨lk, ls⟩, st'⟩ t tk ⟨us, h1, h2⟩ => ?_
    have r := r.tk tk
    have no : ∀ c : Fn, c.owner x.ref = none → ∀ ls, c.settle S.reqId v { x with isOpen := o } resp ls =
        ls.bind fun ls => if ls.length = x.inputs.length ∧ (v → ls.all (· = none)) then
          some (ls.map (.other x.ref), c) else none := fun c hc ls => by
      have : c.index x.ref = .other x.ref := funext fun | none => by simp [Fn.index, hc] | some _ => rfl
      rw [settle_eq]; dsimp only; rw [hc, this]; rfl
    dsimp only
    rw [no _ (by exact r.owner_other n)]
    cases ls with
    | none => simp only [Option.bind_none, ite_self]; exact done (r.rejected ▸ r.closeOther e us)
    | some ls =>
      cases o
      · exact nomatch h1 hs
      have len : ls.length = x.inputs.length := h2 _ hs ls rfl
      by_cases d : v ∧ ∃ a ∈ ls, a ≠ none
      · intro w _ _
        refine .of_forall fun z hz _ _ => .inl ?_
        simp only [map_bind, map_pure] at hz
        refine Ends.holds (P := fun z => z.2.1.flags.Any) (.bind' _ fun _ => .pure _ ?_) _ _ z hz
        exact .inr (.inr (.inr (.inr (.inl (.inr d)))))
      have c : ls.length = x.inputs.length ∧ (v → ls.all (· = none)) := ⟨len, by simpa using d⟩
      have z : ∀ g : Index × Bytes → W.M.Prog Bytes, ((ls.map (Index.other x.ref)).zip x.inputs).mapM g =
          (x.inputs.zip ls).mapM fun p => g (.other x.ref p.2, p.1) := fun g => by
        rw [List.zip_map_left, ← List.zip_swap x.inputs ls, List.map_map, List.mapM_map]; rfl
      simp only [if_true, Option.bind_some, if_pos c, z, map_bind, map_pure]
      rw [map_eq_pure_bind]
      refine (ho.list x.ref x.tag _).bind fun ys _ => .pure ?_
      rintro _ _ (e' | ⟨rfl, e'⟩)
      · exact .inl (.inr (.inr (.inr (.inr (.inr (.inr e'))))))
      · exact .inr ⟨rfl, ⟨rfl, rfl, r.rejected ▸ r.closeOther e us⟩, e'⟩

end Sylvanite.Final.Uc.Mix
