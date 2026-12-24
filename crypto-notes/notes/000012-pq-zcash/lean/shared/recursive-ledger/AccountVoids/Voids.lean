import AccountVoids.VoidImage
import LedgerRules.SlotSortingCores
/-! VOIDS. void r D is D whose hash reads the key z of one account as 0 wherever it hashes a payment key: a note to that account carries the seal, tags, cells
    and txid of a note to pk = 0. The privacy clauses pass from D to void r D. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.VoidMachine
open LedgerRules.Criterion LedgerRules.PassiveSlot List
def patch {W} [DecidableEq W] (r : Rule) (iz : W → Bool) (o : Ops W) : Ops W :=
  { o with H := fun t xs => o.H t (rho (r.mk t) (cls iz o.num r.c) (fun | 2 => o.num 0 | _ => o.num (-1)) 1 2 xs) }
open Classical in
noncomputable def isz (r : Rule) {W} (x : W) : Bool := decide (HEq x r.z)
noncomputable abbrev void (r : Rule) (D : Design) : Design := fun W _ o => D W (patch r (isz r) o)
variable {r : Rule} {D : Design} {a : List Acct} {C : List Role} {s : Acct} {ok : Ords} {mde : Mode} {B Q : List Ev → Bool} {L : Leak}
theorem isz_eq : isz r (W := Term) = (· == r.z) := funext fun x => by by_cases h : x = r.z <;> simp [isz, h]
theorem patch_H (lt t xs) : (patch r (isz r) (symOps lt)).H t xs = .h t (.ofList (r.ru 1 2 t xs)) := by
  rw [isz_eq]; have := rho_map (mk := r.mk t) (ts := r.ts) (ts' := r.ts) (k := kon r.z) (k' := fun | 2 => .num 0 | _ => .num (-1)) (g := id) (a := 1) (b := 2) (l := xs) (fun _ _ => rfl) rfl rfl
  rw [map_id, map_id] at this; exact congrArg (fun l => Term.h t (.ofList l)) this
theorem Img.run {c c' E E' f mv mw} (i : Img c c' E E' f mv mw) : ∀ ms : List _, run E' (World.start c') (ms.map mv).reverse = (run E (World.start c) ms.reverse).map mw
  | [] => congrArg some i.start.symm
  | m :: ms => by rw [map_cons, TwoOrders.run_snoc, TwoOrders.run_snoc, i.run ms]; cases LedgerRules.run E _ ms.reverse; rfl; exact i.step ..
theorem dmap2 {f g : Term → Term} (h : ∀ x, g (f x) = x) (d) : dmap g (dmap f d) = d := by induction d <;> simp_all [dmap]
theorem dmap_w {f : Term → Term} (d) : (dmap f d).words = d.words.map f := by induction d <;> simp_all [dmap, Doc.words]
structure Pair {D D' : Design} (f : Term → Term) (p : Play D a C) (u : Play D' a C) : Prop where
  lt : ∀ x y, u.lt (f x) (f y) = p.lt x y
  x : u.x = p.x
  act : u.act = p.act
  inp : u.ms.map Move.input = (p.ms.map Move.input).map (dmap f)
  view : u.w.view.map (·.wire u.lt) = (p.w.view.map (·.wire p.lt)).map (dmap f)
  good : ∀ mde B, u.good mde B = p.good mde B
section
variable {D D' : Design} {f g : Term → Term} {p : Play D a C} {u : Play D' a C}
theorem Pair.seen (h : Pair f p u) (k m) : u.seen k (m.map (dmap f)) = dmap f (p.seen k m) := by
  simp only [Play.seen, dmap, dmap_list, map_drop, map_append, h.inp, h.view]
theorem Pair.flip (h : Pair f p u) (li : ∀ x, g (f x) = x) (ri : ∀ x, f (g x) = x) : Pair g u p :=
  ⟨fun x y => by rw [← h.lt, ri, ri], h.x.symm, h.act.symm, by simp [h.inp, Function.comp_def, dmap2 li], by simp [h.view, Function.comp_def, dmap2 li], fun _ _ => (h.good ..).symm⟩
theorem Img.pair {k lt t mv mw} (i : Img _ (D' Term (symOps lt)) (symEnv a C p.lt) (kn (symEnv a C lt) k) f mv mw) (l : ∀ x y, lt (f x) (f y) = p.lt x y) (z) :
    Pair f p (⟨lt, t, p.ms.map mv, mw p.w, z⟩ : Play D' a C) := by
  have x : (mw p.w).ev.reverse = p.x := congrArg reverse (i.ev _)
  refine ⟨l, x, Prod.ext (congrArg (map Ev.req) x) (map_map.trans (map_congr_left fun m _ => i.disk m)), map_map.trans ((map_congr_left fun m _ => i.inp m).trans map_map.symm), i.view _, fun mde B => ?_⟩
  simp only [Play.good, Play.named, Play.x, taped, i.fair, i.ev, all_map]
  congr 4; funext m; have := i.named m; dsimp only [Function.comp]; generalize mv m = n at this; cases m <;> cases n <;> exact this
end
theorem first_mv {c : Core Term} {E} {w : World c} {m v y} (h : step E w m = some v) (e : v.ev = .reveal (.pk s) :: y) : m = .reveal (.pk s) := by
  obtain ⟨e', _, b, _, t⟩ := TwoOrders.step_said h; cases b.symm.trans e
  have k := t.kind; cases m <;> cases k; cases t; rfl
theorem first_view {c : Core Term} {E} : ∀ (ms : List (Move c)) {w y}, run E (World.start c) ms.reverse = some w → w.ev = y ++ [.reveal (.pk s)] →
    ∃ V, w.view = V ++ [.w (pkOf c E s)] ∧ V.length = y.length
  | [], _, _, h, e => by cases h; simp [World.start] at e
  | m :: ms, v, y, h, e => by
    rw [TwoOrders.run_snoc] at h; obtain ⟨w, u, h⟩ := bind_some h; obtain ⟨_, d, b, ⟨b', _⟩, _⟩ := TwoOrders.step_said h
    cases y with
    | cons _ y => obtain ⟨V, x, n⟩ := first_view ms u (cons.inj (b.symm.trans e)).2; exact ⟨d :: V, by rw [b', x]; rfl, congrArg (· + 1) n⟩
    | nil =>
      cases first_mv h e
      cases ms with
      | nil => cases u; simp only [step] at h; split at h <;> cases h; exact ⟨[], rfl, rfl⟩
      | cons => rw [TwoOrders.run_snoc] at u; obtain ⟨_, _, u⟩ := bind_some u; obtain ⟨_, _, z, _⟩ := TwoOrders.step_said u; rw [b, z] at e; cases e
/-- the first move shows the key of s, and a move follows -/
def opens (s : Acct) : List Ev → Bool | .reveal (.pk b) :: _ :: _ => b == s | _ => false
theorem opens_ev {x : List Ev} (h : opens s x.reverse = true) : ∃ e y, x = (e :: y) ++ [.reveal (.pk s)] := by
  unfold opens at h; split at h
  · next b e y q => cases eq_of_beq h; rw [reverse_eq_iff, reverse_cons] at q; cases z : (e :: y).reverse; simp at z; exact ⟨_, _, z ▸ q⟩
  · cases h
theorem seen_z {p : Play D a C} (h : opens s p.x = true) {k} (k1 : k ≤ 1) (m) : ∃ l, (p.seen k m).words = l ++ [pkOf (D Term (symOps p.lt)) (symEnv a C p.lt) s] := by
  obtain ⟨e, y, q⟩ := opens_ev h
  obtain ⟨V, v, n⟩ := first_view p.ms.reverse (by rw [reverse_reverse]; exact p.ok) q
  have w : ∀ (l : List (Doc Term)) z, (Doc.list (l ++ [.w z])).words = (Doc.list l).words ++ [z] := fun l z => by induction l <;> simp_all [Doc.list, Doc.words]
  rw [Play.seen, v, drop_append_of_le_length (by simp [n]; omega), map_append]; exact ⟨_, by rw [Doc.words]; erw [w]; rw [← append_assoc]⟩
theorem z_last {d d' : Doc Term} {z l l'} (e : d.skel = d'.skel) (h : d.words = l ++ [z]) (h' : d'.words = l' ++ [z]) : Z d d' z z := by
  have := skel_len e; rw [Z, h, h', zip_append (by simpa [h, h'] using this)]; simp
variable (r D a C s ok mde B Q) in
/-- what the transfer asks of D, of its class B and of the further test Q -/
structure Fit : Prop where
  rule : r.Ok
  prog : TermBytes.Prog D
  cs : Consts D
  serv : ∀ p : Play D a C, Serv (symEnv a C p.lt) p.w
  key : ∀ lt, pkOf (D Term (symOps lt)) (symEnv a C lt) s = r.z
  okf : ∀ lt lt' (f g : Term → Term), (∀ x, f (g x) = x) → (∀ k, f (.num k) = .num k) → (∀ x y, lt' (f x) (f y) = lt x y) → ok lt → ok lt'
  q : ∀ x, Q x = true → x.all aggE = true ∧ opens s x = true
  vd : ∀ (u : Play D a C) (x : List Ev) v b t op l k y, ok u.lt → B x.reverse = true → Q x.reverse = true → u.w.ev = .agg v b t op l k :: y → .agg v b t op l true :: y <:+ x → fair .any u.w = true → k = true
  fl : ∀ q u : Play D a C, ok q.lt → ok u.lt → q.good mde B = true → Q q.x = true → u.act = q.act → Q u.x = true
variable (F : Fit r D a C s ok mde B Q)
include F
theorem i12 (x) : r.f 2 1 (r.f 1 2 x) = x := Rule.inv F.rule (.inl ⟨rfl, rfl⟩) x
theorem i21 (x) : r.f 1 2 (r.f 2 1 x) = x := Rule.inv F.rule (.inr ⟨rfl, rfl⟩) x
theorem h0 (lt x) : (patch r (isz r) (symOps lt)).H 0 [x] = .h 0 (.ofList [x]) := by rw [patch_H, Rule.ru, F.rule.t0, rho_off]
theorem fwd {K y} (h : Term.known (map (r.f 2 1) K) (r.f 2 1 y) = true) : Term.known K y = true := by
  have := Rule.known_f (r := r) (a := 1) (b := 2) rfl h; simpa [Function.comp_def, i21 F] using this
/-- from D to void D -/
theorem up (u : Play D a C) (g : u.x.all aggE = true) : ∃ p : Play (void r D) a C, Pair (r.f 2 1) p u := by
  let lt x y := u.lt (r.f 2 1 x) (r.f 2 1 y)
  have l : ∀ x y, lt (r.f 1 2 x) (r.f 1 2 y) = u.lt x y := fun x y => by simp only [lt, i12 F]
  obtain ⟨mv, mw, i⟩ := img F.prog F.cs a C (symOps u.lt) (patch r (isz r) (symOps lt)) (r.f 1 2) (r.f 2 1) (fun t xs => (F_h ..).trans (patch_H ..).symm) (fun _ => rfl)
    (i12 F) (i21 F) l (fun _ => rfl) (h0 F _) (fun _ => rfl) fun _ _ => rfl
  have : ∀ ms w, run (symEnv a C u.lt) (World.start _) (reverse ms) = some w → w.ev.all aggE = true → run (symEnv a C lt) (World.start _) (ms.map mv).reverse = some (mw w) := fun ms => by
    induction ms with
    | nil => intro w h _; cases h; exact congrArg some i.start.symm
    | cons m ms ih =>
      intro v h g; rw [TwoOrders.run_snoc] at h; obtain ⟨w, z, h⟩ := bind_some h; obtain ⟨_, _, b, _⟩ := TwoOrders.step_said h
      rw [b, all_cons, Bool.and_eq_true] at g; rw [map_cons, TwoOrders.run_snoc, ih w z g.2]
      exact step_mono (κ := Term.known) (fun _ _ => fwd F) (i.serv w (F.serv ⟨_, u.ord, _, _, z⟩)) ((i.step w m).trans (congrArg _ h)) (by rw [i.ev, b]; exact g.1)
  have z := this u.ms.reverse u.w (by rw [reverse_reverse]; exact u.ok) (all_reverse ▸ g); rw [← map_reverse, reverse_reverse] at z
  exact ⟨_, (Img.pair (D' := void r D) (t := Rule.ord_f F.rule (.inr ⟨rfl, rfl⟩) u.ord) i l z).flip (i12 F) (i21 F)⟩
/-- from void D to D, with the next move -/
theorem down (p : Play (void r D) a C) (k : ok p.lt) (g : p.good mde (fun x => B x && Q x) = true) : ∃ u : Play D a C, Pair (r.f 2 1) p u ∧ ∀ m : Move _, ∃ n : Move _, n.input = dmap (r.f 2 1) m.input ∧
    n.formed (symEnv a C u.lt) u.w = m.formed (symEnv a C p.lt) p.w ∧ (step (symEnv a C u.lt) u.w n).isSome = (step (symEnv a C p.lt) p.w m).isSome := by
  let lt x y := p.lt (r.f 1 2 x) (r.f 1 2 y)
  have l : ∀ x y, lt (r.f 2 1 x) (r.f 2 1 y) = p.lt x y := fun x y => by simp only [lt, i21 F]
  have t : StrictTotal lt := Rule.ord_f F.rule (.inl ⟨rfl, rfl⟩) p.ord
  obtain ⟨mv, mw, i⟩ := img F.prog F.cs a C (patch r (isz r) (symOps p.lt)) (symOps lt) (r.f 2 1) (r.f 1 2) (fun t xs => by
      have := i12 F (.h t (.ofList (xs.map (r.f 2 1)))); rw [show r.f 1 2 _ = _ from F_h .., map_map, map_congr_left (f := _ ∘ _) (g := id) fun x _ => i21 F x, map_id] at this
      rw [patch_H]; exact this) (fun _ => rfl) (i21 F) (i12 F) l (h0 F _) (fun _ => rfl) (fun _ => rfl) fun _ _ => rfl
  obtain ⟨fr, -, -, g⟩ := good_fair g; obtain ⟨gb, gq⟩ := Bool.and_eq_true_iff.1 g; obtain ⟨ag, op⟩ := F.q _ gq; obtain ⟨e0, y0, q0⟩ := opens_ev op
  have le : ∀ K x, Term.known K x = true → Term.known (K.map (r.f 1 2)) (r.f 1 2 x) = true := fun _ _ => Rule.known_f rfl
  have kz : ∀ (ms : List (Move (D Term (symOps lt)))) {w y}, run (symEnv a C lt) (World.start _) ms.reverse = some w → w.ev = y ++ [.reveal (.pk s)] →
      (fun y => Term.known (w.K.map (r.f 1 2)) (r.f 1 2 y)) = Term.known w.K := fun ms w y z e => funext fun x => Bool.eq_iff_iff.2 ⟨fun h => by
    obtain ⟨V, v, _⟩ := first_view ms z e; obtain ⟨_, _, hz⟩ := F.rule.hz
    have m : r.z ∈ w.K := TwoOrders.view_K ms z (.w r.z) (by rw [v, F.key]; simp) (.head _)
    have := Rule.known_f (r := r) (a := 2) (b := 1) (Criterion.known_mem (by simpa [Function.comp_def, i12 F, kon] using m) (by show Proper r.z; rw [hz]; trivial)) h
    simpa [Function.comp_def, i12 F] using this, le _ _⟩
  replace kz := fun ms {w y} z e => step_agree (E := symEnv a C lt) (w := w) (κ := fun K y => Term.known (K.map (r.f 1 2)) (r.f 1 2 y)) (kz ms (y := y) z e)
  have : ∀ ms w, run (symEnv a C p.lt) (World.start _) (reverse ms) = some w → w.ev <:+ p.w.ev → fair .any w = true → run (symEnv a C lt) (World.start _) (ms.map mv).reverse = some (mw w) := fun ms => by
    induction ms with
    | nil => intro w h _ _; cases h; exact congrArg some i.start.symm
    | cons m ms ih =>
      intro v h sf fv; rw [TwoOrders.run_snoc] at h; obtain ⟨w, z, h⟩ := bind_some h; obtain ⟨e, _, b, _⟩ := TwoOrders.step_said h
      have fw := TwoOrders.fair_le (step_ok (run_inv z) h).le fv
      have z' := ih w z ((b ▸ suffix_cons .. : w.ev <:+ v.ev).trans sf) fw
      have h' := (i.step w m).trans (congrArg _ h); rw [map_cons, TwoOrders.run_snoc, z']; show step _ _ _ = _
      obtain ⟨y, ey⟩ : ∃ y, v.ev = y ++ [.reveal (.pk s)] := (suffix_concat_iff.1 (q0 ▸ sf)).elim (fun n => nomatch b.symm.trans n) fun ⟨y, n, _⟩ => ⟨y, n⟩
      generalize mv m = n at h'
      cases y with
      | nil => cases first_mv h' ((i.ev v).trans ey); exact h'
      | cons _ y =>
        have s1 := (kz _ z' ((i.ev w).trans (cons.inj (b.symm.trans ey)).2) n).1; erw [h'] at s1
        obtain ⟨v', s1⟩ := Option.isSome_iff_exists.1 s1.symm
        rw [s1]; refine (step_mono le (F.serv ⟨_, t, _, _, z'⟩) s1 ?_).symm.trans h'
        obtain ⟨e', _, b', _, t'⟩ := TwoOrders.step_said s1; obtain ⟨e2, _, b2, _, t2⟩ := TwoOrders.step_said h'
        rw [b']; cases e' <;> try rfl
        have kd := t'.kind; cases n <;> cases kd
        rw [i.ev, i.ev] at b2; have m2 := all_eq_true.1 ag e2 (mem_reverse.2 (sf.subset (b2 ▸ .head _)))
        have := Eq.trans t' (Eq.symm t2); cases e2 <;> cases this; cases (show _ = true from m2)
        exact F.vd ⟨lt, t, _, v', (TwoOrders.run_snoc _ _).trans (Option.bind_eq_some_iff.2 ⟨_, z', s1⟩)⟩ p.w.ev _ _ _ _ _ _ _ (F.okf _ _ _ _ (i12 F) (fun _ => rfl) l k) gb gq b' (by rw [i.ev, ← b2]; exact sf)
          ((agg_fair s1).trans ((i.fair ..).trans fw))
  have z := this p.ms.reverse p.w (by rw [reverse_reverse]; exact p.ok) (suffix_refl _) (fairAny fr)
  have kk := kz _ z ((i.ev _).trans q0); rw [← map_reverse, reverse_reverse] at z
  refine ⟨_, Img.pair (t := t) i l z, fun m => ⟨mv m, i.inp m, (kk _).2.symm.trans (i.formed ..), (kk _).1.symm.trans ?_⟩⟩
  exact (congrArg _ (i.step ..)).trans Option.isSome_map
variable {p q : Play (void r D) a C} {u v : Play D a C}
theorem oeq_tr (x : Pair (r.f 2 1) p u) (y : Pair (r.f 2 1) q v) (o : Q u.x = true) (o' : Q v.x = true) {k} (k1 : k ≤ 1) (m m') :
    OEq p.lt q.lt (p.seen k m) (q.seen k m') ↔ OEq u.lt v.lt (u.seen k (m.map (dmap (r.f 2 1)))) (v.seen k (m'.map (dmap (r.f 2 1)))) := by
  obtain ⟨l, e⟩ := seen_z (F.q _ o).2 k1 (m.map (dmap (r.f 2 1))); obtain ⟨l', e'⟩ := seen_z (F.q _ o').2 k1 (m'.map (dmap (r.f 2 1)))
  rw [F.key, Pair.seen ‹_›] at e e'; rw [x.seen, y.seen]
  have bk : ∀ {d l}, (dmap (r.f 2 1) d).words = l ++ [r.z] → d.words = l.map (r.f 1 2) ++ [r.z] := fun {d l} h => by
    rw [← dmap2 (i21 F) d, dmap_w, h, map_append, map_singleton, F.rule.fz]
  refine ⟨fun h => Rule.oeq_f F.rule (.inr ⟨rfl, rfl⟩) h (z_last h.1 (bk e) (bk e')) (fun _ _ => by rw [← x.lt, i12 F, i12 F]) fun _ _ => by rw [← y.lt, i12 F, i12 F], fun h => ?_⟩
  have := Rule.oeq_f F.rule (.inl ⟨rfl, rfl⟩) h (z_last h.1 e e') (fun _ _ => (x.lt ..).symm) fun _ _ => (y.lt ..).symm
  rwa [dmap2 (i21 F), dmap2 (i21 F)] at this
theorem ok_tr (x : Pair (r.f 2 1) p u) : ok p.lt ↔ ok u.lt := ⟨F.okf _ _ _ _ (i12 F) (fun _ => rfl) x.lt, F.okf _ _ _ _ (i21 F) (fun _ => rfl) (x.flip (i21 F) (i12 F)).lt⟩
theorem wf_f (z : r.z.wf = true) {d d' : Doc Term} (h : (d.words ++ d'.words).all Term.wf = true) : ((dmap (r.f 2 1) d).words ++ (dmap (r.f 2 1) d').words).all Term.wf = true := by
  rw [dmap_w, dmap_w, ← map_append, all_map]; exact all_eq_true.2 fun x m => Rule.built_f (r := r) (a := 2) (b := 1) (fun x h => by cases x <;> first | exact h | cases h) z x false (all_eq_true.1 h x m)
/-- TRANSFER, for every class and leak -/
theorem priv_v (z : r.z.wf = true) (h : PrivAtO D ok mde B L a C) : PrivAtO (void r D) ok mde (fun x => B x && Q x) L a C := by
  intro p q k k' g g' l
  obtain ⟨u, x, m⟩ := down F p k g; obtain ⟨v, y, m'⟩ := down F q k' g'
  rw [← Pair.good ‹_›, UnseenMerges.good_and] at g g'; rw [← x.x, ← y.x] at l; rw [ok_tr F ‹_›] at k k'
  obtain ⟨A, Bc⟩ := h u v k k' g.1 g'.1 l
  refine ⟨fun e => ?_, fun m0 m1 wf f0 f1 e => ?_⟩
  · obtain ⟨t, t0, t1, t2, t3, t4⟩ := A ((oeq_tr F x y g.2 g'.2 (Nat.le_refl _) [] []).1 e)
    have o := F.fl v t k' t0 g'.1 g'.2 t1; obtain ⟨t', d⟩ := up F t (F.q _ o).1
    exact ⟨t', (ok_tr F d).2 t0, d.act.symm.trans (t1.trans y.act), d.good .. ▸ UnseenMerges.good_and.2 ⟨t2, o⟩, by rw [← x.x, ← d.x]; exact t3, (oeq_tr F x d g.2 o (Nat.zero_le _) [] []).2 t4⟩
  · obtain ⟨n0, a0, b0, c0⟩ := m m0; obtain ⟨n1, a1, b1, c1⟩ := m' m1
    rw [← c0, ← c1]; exact Bc n0 n1 (a0 ▸ a1 ▸ wf_f F z wf) (b0.trans f0) (b1.trans f1) (a0 ▸ a1 ▸ (oeq_tr F x y g.2 g'.2 (Nat.zero_le _) [_] [_]).1 e)
theorem count_v (h : CountAtO D ok mde B L a C) : CountAtO (void r D) ok mde (fun x => B x && Q x) L a C := by
  intro p q k k' g g' l e
  obtain ⟨u, x, -⟩ := down F p k g; obtain ⟨v, y, -⟩ := down F q k' g'
  rw [← Pair.good ‹_›, UnseenMerges.good_and] at g g'; rw [← x.x, ← y.x] at l; rw [ok_tr F ‹_›] at k k'
  obtain ⟨f, f1, f2⟩ := h u v k k' g.1 g'.1 l ((oeq_tr F x y g.2 g'.2 (Nat.le_refl _) [] []).1 e)
  have fr : ∀ d, FrO ok mde (fun x => B x && Q x) L p p d → FrO ok mde B L u u (dmap (r.f 2 1) d) := fun _ ⟨t, t0, t1, t2, t3, t4, t5⟩ => by
    obtain ⟨t', d, -⟩ := down F t t0 t2; rw [← d.good, UnseenMerges.good_and] at t2
    exact ⟨t', (ok_tr F d).1 t0, d.act.trans (t1.trans x.act.symm), t2.1, by rw [x.x, d.x]; exact t3, (oeq_tr F x d g.2 t2.2 (Nat.zero_le _) [] []).1 t4, t5 ▸ d.seen 0 []⟩
  refine ⟨fun d => dmap (r.f 1 2) (f (dmap (r.f 2 1) d)), fun d m => ?_, fun d d' m m' z => ?_⟩
  · obtain ⟨t, t0, t1, t2, t3, t4, t5⟩ := f1 _ (fr d m)
    have o := F.fl v t k' t0 g'.1 g'.2 t1; obtain ⟨t', d⟩ := up F t (F.q _ o).1
    exact ⟨t', (ok_tr F d).2 t0, d.act.symm.trans (t1.trans y.act), d.good .. ▸ UnseenMerges.good_and.2 ⟨t2, o⟩, by rw [← y.x, ← d.x]; exact t3, (oeq_tr F x d g.2 o (Nat.zero_le _) [] []).2 t4,
      ((d.flip (i21 F) (i12 F)).seen 0 []).trans (congrArg _ t5)⟩
  · have := congrArg (dmap (r.f 2 1)) z; rw [dmap2 (i12 F), dmap2 (i12 F)] at this
    rw [← dmap2 (i21 F) d, f2 _ _ (fr d m) (fr d' m') this, dmap2 (i21 F)]
theorem whole_v (h : WholeAtO D ok mde B L a C) : WholeAtO (void r D) ok mde (fun x => B x && Q x) L a C := by
  intro p q k k' g g' l n i i'
  obtain ⟨u, x, -⟩ := down F p k g; obtain ⟨v, y, -⟩ := down F q k' g'
  rw [← Pair.good ‹_›, UnseenMerges.good_and] at g g'; rw [← x.x, ← y.x] at l; rw [ok_tr F ‹_›] at k k'
  have nl : ∀ {p : Play (void r D) a C} {u : Play D a C}, Pair (r.f 2 1) p u → (∀ m ∈ p.ms, m.input = .nil) → u.ms.length = p.ms.length ∧ ∀ m ∈ u.ms, m.input = .nil := fun x i =>
    ⟨by simpa using congrArg length x.inp, fun m h => by
      have := x.inp ▸ mem_map_of_mem (f := Move.input) h; rw [map_map] at this; obtain ⟨n, b, e⟩ := mem_map.1 this; rw [← e, Function.comp, i n b]; rfl⟩
  obtain ⟨t, t0, t1, t2, t3⟩ := h u v k k' g.1 g'.1 l ((nl x i).1.trans (n.trans (nl y i').1.symm)) (nl x i).2 (nl y i').2
  have o := t2 ▸ g'.2; obtain ⟨t', d⟩ := up F t (F.q _ o).1
  exact ⟨t', (ok_tr F d).2 t0, d.act.symm.trans (t1.trans y.act), d.x.symm.trans (t2.trans y.x), (oeq_tr F x d g.2 o (Nat.zero_le _) [] []).2 t3⟩
end LedgerRules.VoidMachine
