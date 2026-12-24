import Lang.WfBoth
/-! Soundness of the static check: values fit their widths, and variables outside their scope do not matter. -/
namespace Threshold.Lang
variable {h : Head} {top : Bool} {ix sc sc' : List Nat} {s t : St} {O O' : Oracle}

theorem assign_ok {x : Nat} {w : W} (ha : assign h ix sc x w = .ok sc') :
    w.lim ≤ (h.var x).w.lim ∧ (∀ y ∈ sc', y ∈ x :: sc) ∧ ∀ y ∈ sc, y ∈ sc' := by
  simp only [assign, bind_ok, pure_ok, need_ok, exists_unit, Bool.and_eq_true, decide_eq_true_eq] at ha
  refine ⟨lim_mono ha.1.2, ?_⟩
  rw [← ha.2]; split
  · exact ⟨fun _ => List.mem_cons_of_mem _, fun _ h => h⟩
  · exact ⟨fun _ h => h, fun _ => List.mem_cons_of_mem _⟩

theorem wf_grows (c : Stmt) : ∀ {ix sc sc' : List Nat}, c.wf h top ix sc = .ok sc' → ∀ x ∈ sc, x ∈ sc' := by
  induction c with
  | seq a b iha ihb =>
    intro _ _ _ hc x hx
    obtain ⟨_, h1, h2⟩ := bind_ok.1 hc
    exact ihb h2 x (iha h1 x hx)
  | set x e | reveal x e => intro _ _ _ hc; obtain ⟨_, _, h2⟩ := bind_ok.1 hc; exact (assign_ok h2).2.2
  | call g body res x args arrs _ =>
    intro _ _ _ hc
    simp only [Stmt.wf, bind_ok, need_ok, exists_unit] at hc
    obtain ⟨-, _, -, -, -, -, -, h2⟩ := hc
    cases x with
    | none => exact pure_ok.1 h2 ▸ fun _ h => h
    | some x => exact (assign_ok h2).2.2
  | _ =>
    intro _ _ _ hc
    simp only [Stmt.wf, bind_ok, pure_ok, need_ok, exists_unit] at hc
    intro x hx; grind

theorem InScope.set' (hs : InScope sc s t) (x v : Nat) : InScope sc (s.set x v) (t.set x v) :=
  (hs.set x v).mono fun _ => List.mem_cons_of_mem _
theorem below_of_bnd {a : Vec} {L n : Nat} (hb : Bnd a L) (hL : L ≤ n) : AllBelow n a.toList := fun _ hx => (hb.mono hL).mem hx

/-- The statement with tests of widths, from a typed state, runs as the statement itself does from any state that agrees within
the scope, under any oracle that agrees on byte strings. -/
theorem Stmt.both (ex : List Nat) (hO : ∀ d x j, AllBelow 256 x → O' (d, x, j) = O (d, x, j)) (c : Stmt) :
    ∀ {h : Head} {top : Bool} {ix sc sc' : List Nat} {s t : St}, c.wf h top ix sc = .ok sc' → Typed h s → InScope sc s t → InScope ex s t →
      Both (exec (askO O') keepAll (c.tight h) s) (exec (askO O) keepAll c t) fun s' t' =>
        Typed h s' ∧ InScope sc' s' t' ∧ InScope ex s' t' := by
  induction c with
  | skip => intro _ _ _ _ _ _ _ hc ht hs hx; exact Both.pure ⟨ht, pure_ok.1 hc ▸ hs, hx⟩
  | stop => intro _ _ _ _ _ _ _ _ _ _ _; exact Both.fail
  | seq a b iha ihb =>
    intro _ _ _ _ _ _ _ hc ht hs hx
    obtain ⟨_, h1, h2⟩ := bind_ok.1 hc
    exact (iha h1 ht hs hx).bind fun _ _ e => ihb h2 e.1 e.2.1 e.2.2
  | set x e =>
    intro _ _ _ _ _ _ _ hc ht hs hx
    obtain ⟨_, h1, h2⟩ := bind_ok.1 hc
    refine (Both.value ((Expr.alike ht hs h1).mono (assign_ok h2).1).self).bind fun v _ e => ?_
    obtain ⟨rfl, e⟩ := e
    exact Both.pure ⟨ht.set e, (hs.set x v).mono (assign_ok h2).2.1, hx.set' x v⟩
  | reveal x e =>
    intro _ _ _ _ _ _ _ hc ht hs hx
    obtain ⟨_, h1, h2⟩ := bind_ok.1 hc
    refine (Both.value ((Expr.alike ht hs h1).mono (assign_ok h2).1).self).bind fun v _ e => ?_
    obtain ⟨rfl, e⟩ := e
    exact (Both.emit (e := .reveal [v]) fun y hy => List.mem_singleton.1 hy ▸ Nat.lt_of_lt_of_le e (lim_le_64 _)).bind fun _ _ _ =>
      Both.pure ⟨ht.set e, (hs.set x v).mono (assign_ok h2).2.1, hx.set' x v⟩
  | put a i e =>
    intro h _ _ _ _ s t hc ht hs hx
    simp only [Stmt.wf, bind_ok, pure_ok, exists_unit] at hc
    obtain ⟨h1, h2, rfl⟩ := hc
    refine (Both.shown (Expr.alike ht hs (slice_ok h1).1)).bind fun j _ e1 =>
      (Both.value ((Expr.alike ht hs (slice_ok h1).2.1).mono (narrower_ok h2)).self).bind fun v _ e2 => ?_
    obtain ⟨rfl, -⟩ := e1
    obtain ⟨rfl, e2⟩ := e2
    rw [← hs.arr]
    exact (Both.check _).bind fun _ _ _ => Both.pure ⟨ht.change (fun _ => size_wr) (Bnd.wr (ht.arr a) e2), hs.change .., hx.change ..⟩
  | ite c a b iha ihb =>
    intro h _ _ _ _ s t hc ht hs hx
    simp only [Stmt.wf, bind_ok, pure_ok, exists_unit] at hc
    obtain ⟨h1, _, h2, _, h3, rfl⟩ := hc
    refine (Both.shown (Expr.alike ht hs h1)).bind fun v _ e => ?_
    obtain ⟨rfl, -⟩ := e
    split
    · exact (ihb h3 ht hs hx).mono fun _ _ e => ⟨e.1, e.2.1.mono (wf_grows b h3), e.2.2⟩
    · exact (iha h2 ht hs hx).mono fun _ _ e => ⟨e.1, e.2.1.mono (wf_grows a h2), e.2.2⟩
  | «for» i lo hi b ih =>
    intro h _ _ sc _ s t hc ht hs hx
    simp only [Stmt.wf, bind_ok, pure_ok, need_ok, exists_unit, Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨h1, h2, h3, _, h4, rfl⟩ := hc
    refine (Both.shown ((Expr.alike ht hs h1).mono (lim_le_64 _))).bind fun l _ e1 =>
      (Both.shown ((Expr.alike ht hs h2).mono (lim_le_64 _))).bind fun u _ e2 => ?_
    obtain ⟨rfl, e1⟩ := e1
    obtain ⟨rfl, e2⟩ := e2
    exact Both.loop (R := fun s' t' => Typed h s' ∧ InScope sc s' t' ∧ InScope ex s' t') (B := W.u64.lim) (fun k _ _ hk e =>
      (ih h4 (e.1.set (h3.2 ▸ hk)) (e.2.1.set i k) (e.2.2.set' i k)).mono fun _ _ e =>
        ⟨e.1, e.2.1.mono fun x hx => wf_grows b h4 x (List.mem_cons_of_mem _ hx), e.2.2⟩) _ _ (by omega) ⟨ht, hs, hx⟩
  | call g body res x args arrs ih =>
    intro h _ ix sc sc' s t hc ht hs hx
    simp only [Stmt.wf, bind_ok, need_ok, exists_unit, Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨hg, sg, h1, h2, h3, h4, h5, h6⟩ := hc
    have h4 := forIn_ok (P := fun z : Expr × Var => z.1.wf h sc = .ok () ∧ narrower h z.1 z.2.w = .ok ()) (fun z r e => by
      simp only [bind_ok, pure_ok, exists_unit] at e; exact ⟨e.2.2.symm, e.1, e.2.1⟩) h4
    have h5 := forIn_ok (P := fun z : Slice × Arr => z.1.wf h sc z.2.w z.2.out = .ok ()) (fun z r e => by
      simp only [bind_ok, pure_ok, exists_unit] at e; exact ⟨e.2.2.symm, e.1⟩) h5
    have hn : g.nargs ≤ g.vars.length := by
      simp only [Head.wf, bind_ok, exists_unit, need_ok, Bool.and_eq_true, decide_eq_true_eq] at hg; exact hg.1.2
    have h7 : ∀ y ∈ arrs, y.off.wf h sc = .ok () ∧ y.len.wf h sc = .ok () := fun y hy => by
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
      have := slice_ok (h5 (arrs[j], g.params[j]'(h3.2 ▸ hj)) (List.mem_of_getElem? (i := j) (by simp [List.getElem?_zip_eq_some, hj, ← h3.2])))
      exact ⟨this.1, this.2.1⟩
    refine (Both.values ht hs args g.vars (by omega) h4).bind fun vs _ e1 => (Both.regions ht hs arrs h7).bind fun rs _ e2 => ?_
    obtain ⟨rfl, e1⟩ := e1
    obtain ⟨rfl, e2, e3⟩ := e2
    have hw : ∀ z ∈ (rs.map (·.a)).zip g.params, (h.arr z.1).w = z.2.w := fun z hz => by
      rw [e2, List.zip_map_left] at hz
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hz
      exact (slice_ok (h5 y hy)).2.2
    refine (Both.check _).bind fun _ _ hf => ?_
    rw [← hs.read]
    have hsz : (rs.map s.read).map (·.size) = rs.map (·.len) := by
      rw [List.map_map]; exact List.map_congr_left fun r hr => size_slice (e3 r hr)
    have hF : Typed g (g.frame vs (rs.map s.read)) := by
      refine Typed.frame hg e1 (hsz ▸ hf) (fun j p hp => ?_) fun a ha => ?_
      · cases hr : rs[j]? with
        | none => rw [List.getD_eq_getElem?_getD, List.getElem?_map, hr]; exact Bnd.of_lt (lim_pos _) fun _ hi => absurd hi (Nat.not_lt_zero _)
        | some r =>
          rw [List.getD_eq_getElem?_getD, List.getElem?_map, hr, ← hw (r.a, p) (List.mem_of_getElem? (i := j) (by
            simp [List.getElem?_zip_eq_some, hr, hp]))]
          exact ht.read r
      · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 ha
        have := e3 r hr; have := ht.len r.a; have : (s.read r).size ≤ r.len := size_slice_le; omega
    refine ((ih h1 hF (InScope.refl _) (InScope.refl _)).mono fun _ _ e => And.intro e.1 e.2.1).bind fun u v e => ?_
    have hb : Typed h (back u 0 g.params rs s) := Typed.back 0 _ rs ht (fun k p hp => by
      have := e.1.arr k
      rwa [show g.arr k = p by simp [Head.arr, List.getElem?_append_left (List.getElem?_eq_some_iff.1 hp).1, hp], ← Nat.zero_add k] at this) hw
    have hb' := InScope.back e.2.arrs 0 g.params rs hs
    have hx' := InScope.back e.2.arrs 0 g.params rs hx
    cases x with
    | none =>
      exact (Both.value ((Expr.alike e.1 e.2 h2).mono (lim_le_64 _)).self).bind fun _ _ _ => Both.pure ⟨hb, pure_ok.1 h6 ▸ hb', hx'⟩
    | some x =>
      refine (Both.value ((Expr.alike e.1 e.2 h2).mono (assign_ok h6).1).self).bind fun r _ e => ?_
      obtain ⟨rfl, e⟩ := e
      exact Both.pure ⟨hb.set e, (hb'.set x r).mono (assign_ok h6).2.1, hx'.set' x r⟩
  | xof d dst parts =>
    intro h _ _ sc _ s t hc ht hs hx
    simp only [Stmt.wf, bind_ok, pure_ok, need_ok, exists_unit] at hc
    obtain ⟨h1, h2, -, rfl⟩ := hc
    have h2 := fun y hy => slice_ok (forM_ok h2 y hy)
    refine (Both.regions ht hs parts fun y hy => ⟨(h2 y hy).1, (h2 y hy).2.1⟩).bind fun rs _ e1 =>
      (Both.region ht hs ⟨(slice_ok h1).1, (slice_ok h1).2.1⟩).bind fun r _ e2 => ?_
    obtain ⟨rfl, e1, -⟩ := e1
    obtain ⟨rfl, e2, -⟩ := e2
    rw [← hs.read]
    refine (Both.emit (e := .hash ..) trivial).bind fun _ _ _ => (Both.xof fun j => hO _ _ j fun b hb => ?_).bind fun y _ e => ?_
    · obtain ⟨q, hq, hb⟩ := List.mem_flatMap.1 hb
      obtain ⟨z, hz, e⟩ := List.mem_map.1 (e1 ▸ List.mem_map_of_mem (f := Region.a) hq)
      have := ht.read q
      rw [← e, (h2 z hz).2.2] at this
      exact this.mem hb
    · obtain ⟨rfl, e⟩ := e
      exact Both.pure ⟨ht.write (by rw [e2, (slice_ok h1).2.2]; exact Bnd.toArray (by decide) e), hs.write .., hx.write ..⟩
  | reveals y z =>
    intro h _ _ sc _ s t hc ht hs hx
    simp only [Stmt.wf, bind_ok, pure_ok, need_ok, exists_unit] at hc
    obtain ⟨h1, h2, -, rfl⟩ := hc
    refine (Both.region ht hs ⟨(slice_ok h1).1, (slice_ok h1).2.1⟩).bind fun r _ e1 =>
      (Both.region ht hs ⟨(slice_ok h2).1, (slice_ok h2).2.1⟩).bind fun r' _ e2 => ?_
    obtain ⟨rfl, e1, -⟩ := e1
    obtain ⟨rfl, e2, -⟩ := e2
    rw [← hs.read]
    exact (Both.check _).bind fun _ _ _ => (Both.emit (e := .reveal _) (below_of_bnd (ht.read r') (lim_le_64 _))).bind fun _ _ _ =>
      Both.pure ⟨ht.write (by rw [e1, (slice_ok h1).2.2, ← (slice_ok h2).2.2, ← e2]; exact ht.read r'), hs.write .., hx.write ..⟩
  | commit y z b =>
    intro h _ _ sc _ s t hc ht hs hx
    simp only [Stmt.wf, bind_ok, pure_ok, need_ok, exists_unit] at hc
    obtain ⟨h1, h2, h3, -, rfl⟩ := hc
    refine (Both.region ht hs ⟨(slice_ok h1).1, (slice_ok h1).2.1⟩).bind fun r _ e1 =>
      (Both.region ht hs ⟨(slice_ok h2).1, (slice_ok h2).2.1⟩).bind fun r' _ e2 => ?_
    obtain ⟨rfl, e1, -⟩ := e1
    obtain ⟨rfl, e2, -⟩ := e2
    rw [← hs.read]
    have h4 : Typed h (s.write r (s.read r')) := ht.write (by rw [e1, (slice_ok h1).2.2, ← (slice_ok h2).2.2, ← e2]; exact ht.read r')
    have h5 := hs.write r (s.read r')
    refine (Both.check _).bind fun _ _ _ => ?_
    show Both (monadLift (keepAll _) >>= _) (monadLift (keepAll _) >>= _) _
    rw [← h5.arr, ← h5.arr]
    exact (Both.emit (e := .commit _) ⟨below_of_bnd (h4.arr _) (by rw [e1, (slice_ok h1).2.2]; decide),
      below_of_bnd (h4.arr _) (by rw [show (h.arr b).w = .u8 from (slice_ok h3).2.2]; decide)⟩).bind fun _ _ _ => Both.pure ⟨h4, h5, hx.write ..⟩
  | reply y z =>
    intro h _ _ sc _ s t hc ht hs hx
    simp only [Stmt.wf, bind_ok, pure_ok, need_ok, exists_unit] at hc
    obtain ⟨h1, h2, -, rfl⟩ := hc
    refine (Both.region ht hs ⟨(slice_ok h1).1, (slice_ok h1).2.1⟩).bind fun r _ e1 =>
      (Both.region ht hs ⟨(slice_ok h2).1, (slice_ok h2).2.1⟩).bind fun r' _ e2 => ?_
    obtain ⟨rfl, e1, -⟩ := e1
    obtain ⟨rfl, e2, -⟩ := e2
    rw [← hs.read]
    exact (Both.emit (e := .reply ..) ⟨below_of_bnd (ht.read r) (by rw [e1, (slice_ok h1).2.2]; decide),
      below_of_bnd (ht.read r') (by rw [e2, (slice_ok h2).2.2]; decide)⟩).bind fun _ _ _ => Both.pure ⟨ht, hs, hx⟩

theorem entry_ok {es extra : List Proc} (hP : (Program.check es extra).isOk = true) : ∀ p ∈ es, p.head.wf = .ok () ∧
    p.head.nargs = 0 ∧ (∀ a ∈ p.head.params, a.w = .u8) ∧ ∃ sc, p.body.wf p.head true [] [] = .ok sc := by
  cases e : Program.check es extra with
  | error _ => rw [e] at hP; cases hP
  | ok P =>
    unfold Program.check at e
    obtain ⟨_, h1, -⟩ := bind_ok.1 e
    refine forIn_ok (fun p r k => ?_) h1
    simp only [bind_ok, pure_ok, need_ok, exists_unit, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at k
    grind

/-- **Widths.** For an entry that passes the static check, on byte strings shorter than 2^64: a test at each node of each
expression and at each assignment that the value fits its static width changes no event; stores and replies are bytes; and only
byte strings are hashed. -/
theorem widths_sound {es extra : List Proc} (hP : (Program.check es extra).isOk = true) {p : Proc} (hp : p ∈ es) {ins : List Bytes}
    (hi : ∀ b ∈ ins, b.length < 2 ^ 64 ∧ AllBelow 256 b) (hO : ∀ d x j, AllBelow 256 x → O' (d, x, j) = O (d, x, j)) :
    trace O' p.tight ins = trace O p ins ∧ ∀ e ∈ trace O p ins, e.Words := by
  cases hf : p.head.fits 0 (ins.map (·.length))
  · rw [trace_of_not_fits O p ins hf, trace_of_not_fits O' p.tight ins hf]
    exact ⟨rfl, fun e he => List.mem_singleton.1 he ▸ trivial⟩
  · obtain ⟨h1, -, h2, sc, h3⟩ := entry_ok hP p hp
    have ht : Typed p.head (p.head.frame [] (ins.map (·.toArray))) := by
      refine Typed.frame h1 (fun _ _ => lim_pos _) (by simpa [Function.comp_def] using hf) (fun j a ha => ?_) fun a ha => ?_
      · rw [h2 a (List.mem_of_getElem? ha), List.getD_eq_getElem?_getD, List.getElem?_map]
        cases e : ins[j]? with
        | none => exact Bnd.of_lt (by decide) fun _ hi => absurd hi (Nat.not_lt_zero _)
        | some b => exact Bnd.toArray (by decide) (hi b (List.mem_of_getElem? e)).2
      · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
        exact (hi b hb).1
    rw [trace_of_fits O p ins hf, trace_of_fits O' p.tight ins hf]
    have := Stmt.both [] hO p.body h3 ht (InScope.refl _) (InScope.refl _) [] nofun
    exact ⟨this.1, this.2.1⟩

/-- **Scopes.** A statement that passes the check in the scope sc has the same events from two states that differ only in
variables outside sc, and ends in typed states that differ only outside the scope after it. -/
theorem scopes_sound {c : Stmt} (hc : c.wf h top ix sc = .ok sc') (ht : Typed h s) (hs : InScope sc s t) :
    (full O c s []).2 = (full O c t []).2 ∧ match (full O c s []).1, (full O c t []).1 with
      | some s', some t' => Typed h s' ∧ InScope sc' s' t'
      | none, none => True
      | _, _ => False := by
  have a := fun x => Stmt.both (O := O) [x] (fun _ _ _ _ => rfl) c hc ht (InScope.refl s) (InScope.refl s) [] nofun
  have b := Stmt.both (O := O) [] (fun _ _ _ _ => rfl) c hc ht hs (hs.mono nofun) [] nofun
  refine ⟨(a 0).1.symm.trans b.1, ?_⟩
  have a := fun x => (a x).2.2
  have b := b.2.2
  unfold full
  revert a b
  rcases ((exec (askO O) keepAll (c.tight h) s).run.run []).1 with _ | u <;>
    rcases ((exec (askO O) keepAll c s).run.run []).1 with _ | s' <;>
    rcases ((exec (askO O) keepAll c t).run.run []).1 with _ | t' <;> intro a b <;> try first | exact b | exact a 0 | exact b.elim
  have e := (a 0).2.1
  exact ⟨⟨fun x => (a x).2.2.var x (List.mem_singleton_self x) ▸ b.1.var x, fun y => e.arr y ▸ b.1.arr y, fun y => e.arr y ▸ b.1.len y,
    fun y => e.arr y ▸ b.1.size y⟩, e.arrs.symm.trans b.2.1.arrs, e.nv.symm.trans b.2.1.nv,
    fun x hx => (e.var x hx).symm.trans (b.2.1.var x hx)⟩

end Threshold.Lang
