import Sylvanite.Proof.Math.Uc.RefuseT13Step
/-! A missing ticket, with fresh inputs that have values, gives a forgery. -/
set_option linter.unusedSectionVars false
open ENNReal
namespace Sylvanite.Final.Uc.T13
open Model Scheme
open Sylvanite.Comp hiding pure
variable {Q A O F Leak : Type} [DecidableEq Q] [Field F] [DecidableEq F]
  [Fintype A] [Nonempty A] [Fintype O] [Nonempty O]
  {S : Scheme Q (fun _ => A) Leak} {C : S.ClientSim} {P : Shape S C O F} {U : Aux P} {bytes : O → Bytes}
  {H : Q → A}

theorem mem_mapM {α β : Type} {f : α → Comp Q (fun _ => A) β} {l r} (h : Mem H (l.mapM f) r) :
    List.Forall₂ (fun a b => Mem H (f a) b) l r := by
  induction l generalizing r with
  | nil => cases mem_pure.1 h; exact .nil
  | cons a l ih =>
    simp only [List.mapM_cons, mem_bind, mem_pure] at h
    obtain ⟨b, x, c, y, rfl⟩ := h
    exact .cons x (ih y)

/-- The function has a value at `p`. -/
def Defined (H : Q → A) (keys : List (Option (S.SK × Bytes))) (p : Triple) : Prop :=
  ∃ sk pk l y, keys[p.1]? = some (some (sk, pk)) ∧ Mem H (S.evaluate sk p.2.1 p.2.2) (l, some y)

theorem run_values {ps : List Triple} {w w' : Wd S} {l} (h : Run H (world S) (ps.mapM fun p =>
    (fun r => r.2.isSome) <$> srv (.value p.1 p.2.1 p.2.2)) w (l, w')) (hl : l.all id) :
    ∀ p ∈ ps, Defined H w.sv.keys p := by
  induction ps generalizing w l with
  | nil => simp
  | cons p ps ih =>
    simp only [List.mapM_cons, run_bind, run_pure, run_map, Prod.mk.injEq, srv, run_call, world,
      mem_map] at h
    obtain ⟨_, _, ⟨_, ⟨o, m, rfl, rfl⟩, rfl⟩, l', _, h, rfl, rfl⟩ := h
    rw [servers] at m
    obtain ⟨e, m⟩ := mem_onKey m
    simp only [List.all_cons, id, Bool.and_eq_true] at hl
    refine List.forall_mem_cons.2 ⟨?_, by simpa [e] using ih h hl.2⟩
    rcases m with m | ⟨sk, pk, k, m⟩
    · simp [m] at hl
    obtain ⟨⟨l, y⟩, m, e⟩ := mem_map.1 m
    rw [← e] at hl
    obtain ⟨y, rfl⟩ := Option.isSome_iff_exists.1 hl.1
    exact ⟨sk, pk, l, y, k, m⟩

variable (hL : Laws U bytes H)
include hL

theorem verify_gives (sk t x) : ∃ l o, Gives H (S.evaluate sk t x) (l, o) ∧
    ∀ y, ∃ l', Gives H (S.verify sk t x y) (l', decide (o = some y)) := by
  obtain ⟨o, -, -, l, _, _, a, -, -, -, b⟩ := hL.last.point sk t x
  exact ⟨l, _, a, fun y => (b y).imp fun _ c => c.1⟩

theorem run_final {sv : S.Servers} {i t} {l : List (Bytes × Bytes)} {o}
    (hv : ∀ a ∈ l, Valid H sv.keys (i, t, a.1) a.2) (h : Run H S.servers (every (l.map fun a =>
      Prod.snd <$> call (RG := Srv.Ans Leak) (.check i t a.1 a.2))) sv o) : o.1 = true := by
  induction l generalizing o with
  | nil => cases run_pure.1 h; rfl
  | cons a l ih =>
    simp only [List.map_cons, every_cons, run_bind, run_map, run_pure', run_call] at h
    obtain ⟨_, s₁, ⟨r, m, rfl⟩, c, s₂, m', rfl⟩ := h
    obtain ⟨sk, pk, l₁, k, g⟩ := hv a (.head _)
    simp only [servers, onKey, show sv.keys[i]? = _ from k, mem_map, Prod.mk.injEq] at m
    obtain ⟨_, ⟨x, m, rfl⟩, rfl, rfl⟩ := m
    obtain ⟨_, _, -, z⟩ := verify_gives hL sk t a.1
    obtain ⟨_, z⟩ := z a.2
    have := ih (fun b hb => hv b (.tail _ hb)) m'
    rw [(m.of_gives z).trans (g.of_gives z).symm]
    simpa using this

/-- The fresh inputs that yield pairs. -/
def yields (i : ℕ) (t : Bytes) (o : Option Decoy) : List Triple :=
  if paid i t o then o.toList.flatMap fun e => e.inputs.map (e.i, e.tag, ·) else []

omit hL in
theorem yields_sublist (i t) (l : List (Option Decoy)) : (l.flatMap (yields i t)).Sublist
    (l.reduceOption.flatMap fun e => e.inputs.map (e.i, e.tag, ·)) := by
  induction l with
  | nil => simp
  | cons o l ih =>
    cases o with
    | none => simpa [yields] using ih
    | some e =>
      simp only [List.flatMap_cons, List.reduceOption_cons_of_some]
      refine .append ?_ ih
      unfold yields; split <;> simp

omit hL in
theorem flatten_of {α β γ : Type} {r : α → List β → Prop} {g : α → List γ} {f : β → γ} {p : β → Prop}
    {l : List α} {m} (h : List.Forall₂ r l m) (hr : ∀ a ∈ l, ∀ b, r a b → b.map f = g a ∧ ∀ x ∈ b, p x) :
    m.flatten.map f = l.flatMap g ∧ ∀ x ∈ m.flatten, p x := by
  induction h with
  | nil => simp
  | cons a _ ih =>
    obtain ⟨u, v⟩ := hr _ (.head _) _ a
    obtain ⟨u', v'⟩ := ih fun a ha => hr a (.tail _ ha)
    exact ⟨by rw [List.flatten_cons, List.map_append, u, u', List.flatMap_cons],
      fun x hx => (List.mem_append.1 hx).elim (v x) (v' x)⟩

theorem pairs_spec {b : Books F} {d : Desk Q O F} {w : Wd S} (h : Cnt P bytes H (bv b) (view (d, w)))
    (hd : ∀ p ∈ d.nonces, Defined H w.sv.keys p) {i t l} (m : Mem H (pairs P bytes b d w.sts i t) l) :
    l.map (fun a => (i, t, a.1)) =
        (b.known.filter (here i t)).map Prod.fst ++ d.sessions.flatMap (yields i t) ∧
      ∀ a ∈ l, Valid H w.sv.keys (i, t, a.1) a.2 := by
  simp only [pairs, mem_bind, mem_pure] at m
  obtain ⟨l₁, m₁, l₂, m₂, rfl⟩ := m
  have a₁ := flatten_of (m := l₁.map ([·])) (f := fun a => (i, t, a.1)) (g := fun k : Triple × F => [k.1])
    (p := fun a => Valid H w.sv.keys (i, t, a.1) a.2) (List.forall₂_map_right_iff.2 ((mem_mapM m₁).imp
      (S := fun k a => ∃ x, [a] = [x] ∧ Mem H _ x) fun _ a x => ⟨a, rfl, x⟩)) (r := fun k a => ∃ x, a = [x] ∧ Mem H _ x) ?_
  have a₂ := flatten_of (f := fun a => (i, t, a.1)) (g := fun a => yields i t a.1)
    (p := fun a => Valid H w.sv.keys (i, t, a.1) a.2) (mem_mapM m₂) ?_
  · have z : (d.sessions.zip w.sts).map Prod.fst = d.sessions :=
      List.map_fst_zip (h.len₁.trans h.len₂.symm).le
    simp only [← List.flatMap_def, List.flatMap_singleton'] at a₁
    refine ⟨?_, fun x hx => (List.mem_append.1 hx).elim (a₁.2 x) (a₂.2 x)⟩
    rw [List.map_append, a₁.1, a₂.1, ← List.flatMap_map Prod.fst (yields i t), z, ← List.map_eq_flatMap]
    rfl
  · rintro ⟨o, st⟩ ha r m
    obtain ⟨j, hj⟩ := List.getElem?_of_mem ha
    obtain ⟨j₁, j₂⟩ := List.getElem?_zip_eq_some.1 hj
    rcases o with _ | e
    · cases mem_pure.1 m; simp [yields]
    have em : some e ∈ d.sessions := List.mem_of_getElem? j₁
    obtain ⟨n, sk, ck, st', l₁, l₂, k, g₁, g₂, g₃⟩ := h.base j e.i e.pk e.tag e.req e.inputs
      (by simp [view, cores, show d.sessions[j]? = _ from j₁, core])
    cases j₂.symm.trans g₂
    dsimp only at m
    split_ifs at m with c f
    · cases mem_pure.1 m; simp [yields, paid_some, show ¬ _ from c]
    all_goals obtain ⟨rfl, rfl⟩ := Prod.mk.inj (not_not.1 c)
    · cases mem_pure.1 m
      obtain ⟨x, y⟩ := h.forged e em f
      refine ⟨by simp [yields, paid_some, x], fun a ha => ?_⟩
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
      obtain ⟨y, z⟩ := Option.isSome_iff_exists.1 (y x hx)
      obtain ⟨_, _, z', -⟩ := List.lookup_eq_some_iff.1 z
      rw [show d.won.lookup _ = _ from z]
      exact h.won (_, y) (z' ▸ by simp)
    cases z : e.honest with
    | none => rw [z] at m; cases mem_pure.1 m; simp [yields, paid_some, z]
    | some a =>
      rw [z] at m
      obtain ⟨o, m', rfl⟩ := mem_map.1 m
      obtain ⟨-, sk', pk', req, l₃, k', r₁, r₂⟩ := h.honest e em f a z
      cases k.symm.trans k'
      have : ∀ xs : List Bytes, (∀ x ∈ xs, x ∈ e.inputs) → ∃ ys, List.Forall₂
          (fun x y => ∃ l₃, Gives H (S.evaluate sk e.tag x) (l₃, some y)) xs ys := fun xs hx => by
        induction xs with
        | nil => exact ⟨[], .nil⟩
        | cons x xs ih =>
          obtain ⟨ys, u⟩ := ih fun y hy => hx y (.tail _ hy)
          obtain ⟨_, _, l, y, k', g⟩ := hd (e.i, e.tag, x) (List.mem_flatMap.2 ⟨e,
            List.reduceOption_mem_iff.2 em, List.mem_map.2 ⟨x, hx x (.head _), rfl⟩⟩)
          cases k.symm.trans k'
          obtain ⟨_, _, g', -⟩ := verify_gives hL sk e.tag x
          cases g.of_gives g'
          exact ⟨y :: ys, .cons ⟨_, g'⟩ u⟩
      obtain ⟨ys, u⟩ := this _ fun _ => id
      rw [(hL.correct sk _ _ ck (h.made _ (List.mem_of_getElem? k)) g₁ _ _ _ _ _ g₃).2 _ _ _ r₁ r₂ ys u o m',
        Option.getD_some]
      refine ⟨?_, fun a ha => ?_⟩
      · simp only [yields, paid_some, z, Option.isSome_some, and_self, decide_true, if_true,
          Option.toList_some, List.flatMap_singleton]
        conv_rhs => rw [← List.map_fst_zip (l₂ := ys) u.length_eq.le, List.map_map]
        rfl
      · obtain ⟨_, g⟩ := List.forall₂_zip u (show (a.1, a.2) ∈ _ from ha)
        obtain ⟨_, _, g', v⟩ := verify_gives hL sk e.tag a.1
        obtain ⟨l, v⟩ := v a.2
        cases (mem_of_gives g).of_gives g'
        exact ⟨sk, _, l, k, by simpa using mem_of_gives v⟩
  · rintro ⟨p, v⟩ hk _ ⟨x, rfl, m⟩
    obtain ⟨hk', c⟩ := List.mem_filter.1 hk
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (of_decide_eq_true c)
    obtain ⟨r, a, g⟩ := h.known _ hk'
    obtain ⟨_, m', rfl⟩ := mem_map.1 m
    cases mem_ask.1 m'
    simpa [show b.f.keys[p.1]? = _ from a, view] using g

omit hL in
theorem length_yields {i t n} {l : List (Option Decoy)} (h : ∀ e, some e ∈ l → e.inputs.length = n) :
    (l.flatMap (yields i t)).length = n * l.countP (paid i t) := by
  induction l with
  | nil => simp
  | cons o l ih =>
    rw [List.flatMap_cons, List.length_append, ih fun e he => h e (.tail _ he), List.countP_cons, yields]
    split
    · cases o with
      | none => simp [paid] at *
      | some e => simp [h e (.head _), Nat.mul_add, Nat.add_comm]
    · simp

theorem oneMore {b : Books F} {d : Desk Q O F} {w : Wd S} (h : Cnt P bytes H (bv b) (view (d, w)))
    (hd : ∀ p ∈ d.nonces, Defined H w.sv.keys p) (ht : ¬ Touch b d.nonces) {i t l}
    (hs : b.short = some (i, t)) (m : Mem H (pairs P bytes b d w.sts i t) l) :
    S.OneMore w.book (i, t, l.take (w.book.cnt i t * S.nOut + 1)) := by
  obtain ⟨e, -⟩ := pairs_spec hL h hd m
  obtain ⟨c, n⟩ := h.short i t hs
  simp only [Touch, not_or, not_not, not_exists, not_and] at ht
  refine ⟨fun z => c (h.corrupt z), ?_, ?_, fun _ _ => by simp [show w.book.given = [] from h.given]⟩
  · have := congrArg List.length e
    rw [List.length_map, List.length_append, List.length_map, ← List.countP_eq_length_filter,
      length_yields (n := S.nOut) fun x hx => by
        obtain ⟨j, hj⟩ := List.getElem?_of_mem hx
        exact (h.base j x.i x.pk x.tag x.req x.inputs (by simp [view, cores, hj, core])).1] at this
    rw [List.length_take, this, Nat.mul_comm]
    exact min_eq_left n
  · refine List.Nodup.sublist ((List.take_sublist ..).map _) (.of_map (i, t, ·) ?_)
    rw [List.map_map]
    refine e ▸ List.nodup_append.2 ⟨h.nodup.sublist (List.filter_sublist.map _),
      ht.1.sublist (yields_sublist ..), ?_⟩
    rintro p hp _ hq rfl
    exact ht.2 p ((yields_sublist ..).subset hq) ((List.filter_sublist.map _).subset hp)

omit hL in
theorem _root_.Sylvanite.Final.Uc.against_omu {free : Q → Prop} {cKey cLoad cBlind cEval cFin cVal cExt : ℕ}
    (h : Setting U bytes free cKey cLoad cBlind cEval cFin cVal cExt) {lim : ℕ∞} {α : Type}
    {Z : Env (Rom Q A) free Leak α} {qH m : ℕ} :
    Pr (against U bytes lim qH m Z (S.clients ⊤)) Wins ≤
      S.omuAdv (forger P bytes U.tools lim qH m Z) := by
  rw [omuAdv, ← pr_true_eq]
  refine ((rom_lift (Φ := fun x y => Wins x → y = true) (ε := 0) fun H => ?_).pr_le
    fun _ _ a b => a b).trans_eq (add_zero _)
  change Lift _ _ ((pl _).eval H) ((pl _).eval H)
  rw [serve_both _ _ _ [] {}]
  simp only [judged, omu, forger, red, wrap_bind, serve_bind, serve_keeping, serve_desk, bind_map_left,
    map_bind, pl_bind, eval_bind, Functor.map_map]
  rw [PMF.bind_bind]
  refine Lift.bind_same _ fun o ho => Lift.of_forall (fun x hx y hy => ?_) _
  rintro ⟨w₁, w₂, w₃⟩
  obtain ⟨b, d, w⟩ := o
  have top : Top P bytes H b (d, w) := top_books (h.laws H) ho
  change Mem H _ x at hx
  rw [pl_map] at hx
  obtain ⟨⟨_, w'⟩, hx', rfl⟩ := mem_map.1 hx
  obtain ⟨l, hl, rfl⟩ := (run_map (o := (_, w'))).1 hx'
  obtain ⟨⟨i, t⟩, hs⟩ := Option.isSome_iff_exists.1 w₁
  dsimp only at hs w₂ w₃ hy
  have cnt := top.resolve_left fun z => nomatch hs.symm.trans z.2
  have df := run_values hl w₃
  obtain ⟨⟨⟨f, bk⟩, sv⟩, m₁, m₂⟩ := (PMF.mem_support_bind_iff ..).1 hy
  change Run H _ _ _ _ at m₁
  simp only [hs, pub, wrap_map, wrap_alone, Functor.map_map] at m₁
  obtain ⟨ps, m₁, e⟩ := run_map.1 m₁
  obtain ⟨m₁, rfl⟩ := run_pub.1 m₁
  cases e
  change Mem H _ y at m₂
  rw [pl_map, if_pos (oneMore (h.laws H) cnt df w₂ hs m₁)] at m₂
  obtain ⟨o, m₃, rfl⟩ := mem_map.1 m₂
  exact run_final (h.laws H) (fun a ha => (pairs_spec (h.laws H) cnt df m₁).2 a (List.mem_of_mem_take ha)) m₃

end Sylvanite.Final.Uc.T13
