import Rime.Mldsa87.Proof.Stamped.StampBase
open Common.Hop Rime.Mldsa87.Share.Hop
noncomputable section
namespace Rime.Mldsa87.Share.Stamp
open Classical Common Rime.Mldsa87.Share.Hop
open Function hiding eval
open Shared.Games Shared.GamesRime
open Rime.Mldsa87.Stamped (Batch)
variable {ρ : Row} {W : World ρ.n} (C' : PieceSet (Gs ρ W)) (A : Player ρ W)

def Done (P : Plan ρ W) (pads : Fin W.qC → Option Dig) : Prop := ∀ j ∈ P.S.1, ((P.slot j).elim pads some).isSome
theorem Done.update {P : Plan ρ W} {pads} (h : Done P pads) (n d) : Done P (_root_.Function.update pads n (some d)) := fun j hj => by
  have := h j hj
  cases e : P.slot j with
  | inr v => rfl
  | inl m => rw [e] at this; by_cases c : m = n <;> simp_all [update_apply]
def free (b : Book ρ W) : Set (Low ρ W ⊕ Pt ρ W) := {c | ∃ n, c = .inl (.dig n) ∧ ∀ P ∈ b.plans, P.n = n → ¬ Done P b.pads}
theorem set_tied (new : Bool) (st : Stem ρ) (a : Tok ρ W) (b : Book ρ W) (u : Held ρ W) {T T'} (r : Spare own (free b) T T')
    (pad : b.pads a.n = none) (once : (b.plans.map (·.n)).Nodup) : Tied (fun x y => x.1 = y.1 ∧ y.2.1 = x.2.1 ∧
      Spare own (free { b with pads := update b.pads a.n (some ((x.1.map (·.2.1)).getD 0)) }) x.2.2 y.2.2)
    (lazyBy (cells ρ W) (Common.Hop.under Low.Ans (host new)) (.inl (.set (law st a b))) (u, T))
    (lazyBy (cells ρ W) (host' new) (.inl (.set (law st a b))) (u, T')) := by
  have sub (d : Dig) : free { b with pads := update b.pads a.n (some d) } ⊆ free b := fun _ ⟨n, e, f⟩ =>
    ⟨n, e, fun P m q k => f P m q (k.update a.n d)⟩
  refine Tied.map (r := fun x y => x.1 = y.1 ∧
    Spare own (free { b with pads := update b.pads a.n (some ((x.1.1.map (·.2.1)).getD 0)) }) x.2 y.2) ?_
    fun x y e => ⟨by rw [e.1], by rw [e.1], e.2⟩
  simp only [Common.Hop.under, host, host']
  by_cases h : Fits (law st a b) u
  swap
  · rw [if_neg h, if_neg h]; exact .pure ⟨rfl, r.mono (sub _)⟩
  rw [if_pos h, if_pos h]
  refine .draw _ fun z hz => ?_
  obtain ⟨d, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hz
  cases new
  · exact Tied.drop _ fun _ => .pure ⟨rfl, r.mono (sub d)⟩
  let z := ((dues st a b d).map (·.1), d, dues st a b d)
  have := Tied.map (r' := fun x y => x.1 = y.1 ∧
      Spare own (free { b with pads := update b.pads a.n (some ((x.1.1.map (·.2.1)).getD 0)) }) x.2 y.2)
    (f := fun X => ((some z, u.1 + 1, X), T)) (f' := fun x => ((some z, u.1 + 1, x.1), x.2))
    (fill_tied (dues st a b d) (once.sublist (dueBy_sub ..)) r (fun p m => ?_) u.2)
    fun x y e => ⟨by rw [e.1], e.2.mono fun c m => ⟨sub _ m, fun p hp q => ?_⟩⟩
  · rw [PMF.map_comp, ← lazyT_map (fun X => (some z, u.1 + 1, X))] at this
    exact this
  · obtain ⟨P, m, hi, sl, -, e⟩ := mem_dueBy (x := p.1) (v := p.2) m
    refine ⟨p.2, rfl, fun P' m' e' k => ?_⟩
    obtain rfl := List.inj_on_of_nodup_map once m' m (e'.trans e.symm)
    simpa [sl, pad] using k _ hi
  · obtain ⟨P, m', -, -, k, e⟩ := mem_dueBy (x := p.1) (v := p.2) hp
    obtain ⟨n, e', f⟩ := m
    exact f P m' (e.trans (Low.dig.inj (Sum.inl.inj (q.symm.trans e')))) (point_known k).1
theorem drawn (new : Bool) : worth (lazyBy (cells ρ W) (Common.Hop.under Low.Ans (host new))) (Share.Hop.whole C' stamping false A) ((0, fun _ => none), fun _ => none) =
    worth (lazyBy (cells ρ W) (host' new)) (Share.Hop.whole C' stamping false A) ((0, fun _ => none), fun _ => none) := by
  let Rel (K : Kept ρ W) (s : Held ρ W × Tab (Wide ρ W)) (K' : Kept ρ W) (s' : Held ρ W × Tab (Wide ρ W)) : Prop :=
    K = K' ∧ s'.1 = s.1 ∧ Spare own (free K.book) s.2 s'.2
  let H := lazyBy (cells ρ W) (Common.Hop.under Low.Ans (host new)); let H' := lazyBy (cells ρ W) (host' new)
  have read (K z s s') (r : Rel K s K s') : Read H H' Rel K K (lifted z) s (lifted z) s' := by
    obtain ⟨l, T⟩ := s; obtain ⟨_, T'⟩ := s'; obtain ⟨-, rfl, r⟩ := r
    exact (calm_tied (calm new _) (same new _) (quiet z) r).mono fun a b x => ⟨x.1, rfl, x.2.2.1.trans x.2.1.symm, x.2.2.2⟩
  have M := match_same (H := H) (H' := H') (Rel := Rel) (dig := fun _ _ => pure 0) (dig' := fun _ _ => pure 0) (μ := innerBy lifted)
    (act := false) (named := false) (fun _ _ _ _ r => r.1) read
    (fun K K₁ s s' e e' _ r => ⟨rfl, r.2.1, by simpa only [free, e, e'] using r.2.2⟩) fun i S a lab v => ⟨fun K t _ t' r => by
      obtain rfl := r.1; exact (read_via (read K) _ t t' r).at fun _ _ _ r => r⟩
  refine worth_eq C' (Rel := Rel) (sharp := false) (m := stamping) (m' := stamping)
    ⟨fun x K t _ t' r => ?_, M.f, M.close, M.mask, M.looked, M.note, M.made, M.signed⟩ tame ?_
    (fun e => absurd e Bool.false_ne_true) ⟨rfl, rfl, fun _ _ => rfl, fun _ ⟨n, e, _⟩ => ⟨⟨n, e⟩, rfl⟩⟩ A
  · obtain rfl := r.1; exact read_reads (read K) r _ _ _ _
  rintro s G i l a c t _ t' tidy hG o - r
  obtain rfl := r.1
  obtain ⟨pad, -, once⟩ := unbound tidy hG o
  have plan : Tied (fun x y => (x.1 = y.1 ∧ Rel x.1.2 x.2 x.1.2 y.2) ∧ x.1.2.book.pads a.n = none ∧ (x.1.2.book.plans.map (·.n)).Nodup)
      (lawWith H (stamping.plan G i a c s.kept) t) (lawWith H' (stamping.plan G i a c s.kept) t') := by
    rw [show (stamping (ρ := ρ) (W := W)).plan = planWith lifted (hashes lifted false false) fun _ _ => pure 0 from rfl]
    unfold planWith
    split_ifs with h
    · refine Read.bind (read_hashes (read _) r _ _ _ _) fun tr t t' r =>
        Read.bind (read_slots (read _) r _ _ _ _ _) fun sl t t' r => .pure ⟨⟨rfl, rfl, r.2.1, r.2.2.mono ?_⟩, pad,
          List.nodup_cons.2 ⟨h.2, once⟩⟩
      exact fun c ⟨n, e, f⟩ => ⟨n, e, fun P m => f P (List.mem_cons_of_mem _ m)⟩
    · exact .pure ⟨⟨rfl, r⟩, pad, once⟩
  unfold At binds
  rw [lawWith_bind, lawWith_bind]
  refine plan.bind ?_
  rintro ⟨⟨_, K⟩, u₀, T⟩ ⟨_, u, T'⟩ ⟨⟨rfl, -, e, r⟩, pad, once⟩
  obtain rfl : u = u₀ := e
  dsimp only at r pad once ⊢
  rw [lawWith_map, lawWith_map]
  exact Tied.map (r := fun x y => x.1 = y.1 ∧ y.2.1 = x.2.1 ∧ Spare own (free (K.bound G.gid i a c x.1).book) x.2.2 y.2.2)
    (.draw _ fun sd _ => (set_tied new (G.gid, i) a K.book u r pad once).bind fun x y e => .pure ⟨by rw [e.1], e.2⟩)
    fun x y e => ⟨e.1, e.1 ▸ rfl, e.2⟩

variable (G : (c : Low ρ W ⊕ Pt ρ W) → Wide ρ W c)
def place : (z : Low ρ W) → (c : Low ρ W ⊕ Pt ρ W) × (Wide ρ W c → z.Ans)
  | .s (.stamp a b c d e) => ⟨.inr (.stamp a b c d e), id⟩
  | z => ⟨.inl z, id⟩
def table : Table ρ W := fun z => (place z).2 (G (place z).1)
def seen (new : Bool) (s : Held ρ W) : Table ρ W := fun z => eval (fun y => (eval G (host' new y s)).1) (lifted z)
theorem answered (new : Bool) (s : Held ρ W) : Answers (fun y s => fixed G (host' new y s)) lifted s (seen G new s) := fun z =>
  calm_fixed (own := own) (fun y h => same new s y h ▸ calm new s y h) G (quiet z) (noDraw_lifted z)
theorem seen_reads (new : Bool) (s : Held ρ W) {b b' : Book ρ W} (e : b'.cells = b.cells) (e' : b'.stamps = s.2) (x : Pt ρ W) :
    eval (seen G new s) (reads call true false (clear b) x) = eval (table G) (reads call true false b' x) := by
  cases x <;> simp only [reads] <;> try rfl
  · rw [e]; show eval _ ((b.cells _).elim _ _) = _; cases b.cells _ <;> rfl
  · rw [e']; show (eval G (second (host new (.ask _) s))).1 = _; simp only [host]; cases s.2 _ <;> rfl
def planAt (g : Table ρ W) (D : Dig) (H : Group (Gs ρ W)) (i : Fin ρ.n) (a : Tok ρ W) (c : Batch ρ) (K : Kept ρ W) : Kept ρ W :=
  if K.book.Opens i a then K.planned H ⟨a.n, a.S, c, eval g (slots call K.book H.gid i a c.cms), B.take 64 (g (.f H.pk.encode)), D⟩ else K
theorem law_plan {Q τ : Type} {R : Q → Type} {H : (y : Q) → τ → PMF (R y × τ)} {low t g} (h : Answers H low t g) {dig D} {a : Tok ρ W}
    (d : ∀ tr, lawWith H (dig a.n tr) t = .pure (D, t)) (P i c K) :
    lawWith H (planWith low (hashes low false false) dig P i a c K) t = .pure (((), planAt g D P i a c K), t) := by
  unfold planWith planAt
  split_ifs
  · show lawWith H (Prog.bind (low _) _) t = _
    rw [lawWith_bind, h, PMF.pure_bind]
    show lawWith H (Prog.bind _ _) t = _
    rw [lawWith_bind, ← slots_via, lawWith_via h (noDraw_slots noDraw_call ..), PMF.pure_bind]
    show lawWith H (Prog.bind _ _) t = _
    rw [lawWith_bind, d, PMF.pure_bind]; rfl
  · rfl
theorem law_binds (new : Bool) (P i a c K) {s : Held ρ W} (h : s.1 < W.qC) : let K₁ := planAt (seen G new s) 0 P i a c K
    lawWith (fun y s => fixed G (host' new y s)) (binds stamping P i a c K) s = (unif Seed).bind fun sd => (unif Dig).bind fun pad =>
      .pure (((sd, pad), K₁.bound P.gid i a c (sd, pad)), s.1 + 1, if new then
        (dues (P.gid, i) a K₁.book pad).foldl (fun (t : Pt ρ W → Option Dig) p => update t p.1 (some (G (.inl (.dig p.2))))) s.2 else s.2) := by
  intro K₁
  rw [binds, lawWith_bind]
  rw [show lawWith _ (stamping.plan P i a c K) s = _ from law_plan (answered G new s) (dig := fun _ _ => pure 0) (fun _ => rfl) P i c K,
    PMF.pure_bind, lawWith_map]
  show PMF.map _ (PMF.bind _ fun sd => PMF.bind (fixed G (host' new (.inl (.set _)) s)) _) = _
  rw [host', if_pos ⟨h, mass _ _ _⟩, PMF.map_bind]
  refine congrArg _ (funext fun sd => ?_)
  rw [fixed, law, PMF.bind_map, PMF.bind_bind, PMF.map_bind]
  refine congrArg _ (funext fun pad => ?_)
  cases new
  · exact (congrArg _ (PMF.pure_bind ..)).trans (PMF.pure_map ..)
  · simp only [comp, fixed_map, if_true, fixed_fill, PMF.pure_map, PMF.pure_bind, lawWith]; rfl
variable {Rel : Kept ρ W → Held ρ W → Kept ρ W → Unit → Prop} {new : Bool}
theorem matched {plan} (book : ∀ K s K', Rel K s K' () → K'.book.cells = K.book.cells ∧ K'.book.stamps = s.2)
    (keep : ∀ (K K' K₁ K₁' : Kept ρ W) s, K₁.book = K.book → K₁.opened = K.opened → K₁'.book = K'.book → Rel K s K' () → Rel K₁ s K₁' ())
    (made : ∀ i n d K s K', Rel K s K' () → Rel (K.made i n d) s (K'.made i n d) ()) :
    Match (fun y s => fixed G (host' new y s)) (still (table G)) Rel stamping { moved true with plan := plan } := by
  refine ⟨fun x K s K' _ r => ?_, fun y K s K' _ r => ?_, fun st n K s K' _ r => Read.map ?_ _, fun i S a lab v => ⟨fun K s K' _ r => ?_⟩,
    fun x d K s K' _ r => ?_, fun _ _ K s K' _ => keep K K' _ _ s rfl rfl rfl, fun i n d K s K' _ => made i n d K s K',
    fun _ K s K' _ => keep K K' _ _ s rfl rfl rfl⟩
  · show Read _ _ _ _ _ (reads _ _ _ _ _) _ (reads _ _ _ _ _) _
    rw [← reads_via lifted]
    exact (answered G new s).plain (noDraw_reads noDraw_call ..) (noDraw_reads noDraw_call ..)
      (seen_reads G new s (book _ _ _ r).1 (book _ _ _ r).2 x) r
  · exact (answered G new s).plain (g' := table G) (p := call (Low.f y)) (p' := call (Low.f y)) (noDraw_call _) (noDraw_call _) rfl r
  · exact (answered G new s).plain (g' := table G) (p := call (Low.tok n)) (p' := call (Low.tok n)) (noDraw_call _) (noDraw_call _) rfl r
  · refine ((answered G new s).plain (g' := table G) (noDraw_pairs i S lab) (noDraw_pairs i S lab) ?_ r).at fun _ _ _ r => r
    simp only [pairs, eval_each]; funext j; split_ifs <;> rfl
  · split_ifs <;> exact keep K K' _ _ s rfl rfl rfl r
theorem before : worth (fun y s => fixed G (host' false y s)) (Share.Hop.whole C' stamping false A) (0, fun _ => none) =
    worth (still (table G)) (Share.Hop.whole C' (moved true) false A) () := by
  let Rel (K : Kept ρ W) (s : Held ρ W) (K' : Kept ρ W) (_ : Unit) : Prop := K'.book.cells = K.book.cells ∧
    K'.book.stamps = s.2 ∧ K'.book.plans = [] ∧ s.1 = K.opened.length
  refine worth_eq C' (Rel := Rel) (sharp := false) (matched G (plan := (moved true).plan) (fun _ _ _ r => ⟨r.1, r.2.1⟩) (fun _ _ _ _ _ a b c r => ?_) fun _ _ _ _ _ _ r => r) tame ?_
    (fun e => absurd e Bool.false_ne_true) ⟨rfl, rfl, rfl, rfl⟩ A
  · simp only [Rel, a, b, c]; exact r
  intro s P i l a c t K' _ tidy hG o _ r
  unfold At
  rw [law_binds G false P i a c _ (r.2.2.2 ▸ (unbound tidy hG o).2.1)]
  have e : (planAt (seen G false t) 0 P i a c s.kept).book.cells = s.kept.book.cells ∧
      (planAt (seen G false t) 0 P i a c s.kept).opened = s.kept.opened := by unfold planAt; split_ifs <;> exact ⟨rfl, rfl⟩
  refine .draw _ fun sd _ => .draw _ fun pad _ => .pure ⟨rfl, ?_, ?_, r.2.2.1, ?_⟩
  · exact congrArg (update · _ _) (r.1.trans e.1.symm)
  · simp only [Kept.shows, Book.bound, Book.due, r.2.2.1, List.filterMap_nil, List.foldl_nil]; exact r.2.1
  · simp only [Kept.shows, List.length_cons, e.2, r.2.2.2]
def setD (P : Plan ρ W) : Plan ρ W := { P with D := G (.inl (.dig P.n)) }
theorem after : worth (fun y s => fixed G (host' true y s)) (Share.Hop.whole C' stamping false A) (0, fun _ => none) =
    worth (still (table G)) (Share.Hop.whole C' salted false A) () := by
  let Rel (K : Kept ρ W) (s : Held ρ W) (K' : Kept ρ W) (_ : Unit) : Prop :=
    K'.book = { K.book with stamps := s.2, plans := K.book.plans.map (setD G) } ∧ s.1 = K.opened.length
  refine worth_eq C' (Rel := Rel) (sharp := false) (m' := { moved true with plan := planWith call (hashes call false false) fun n _ => call (Low.dig n) })
    (matched G (fun _ _ _ r => by rw [r.1]; exact ⟨rfl, rfl⟩) (fun _ _ _ _ _ a b c r => ?_) fun _ _ _ _ _ _ r => ⟨?_, r.2⟩) tame ?_
    (fun e => absurd e Bool.false_ne_true) ⟨rfl, rfl⟩ A
  · simp only [Rel, a, b, c]; exact r
  · simp only [Kept.made, r.1]
  intro s P i l a c t K' _ tidy hG o _ r
  unfold At
  rw [law_binds G true P i a c _ (r.2 ▸ (unbound tidy hG o).2.1), binds, lawWith_bind]
  erw [law_plan (answers_still (table G)) (dig := fun n _ => call (Low.dig n)) (fun _ => answers_still (table G) (.dig a.n)) P i c K']
  rw [PMF.pure_bind]
  have e : Rel (planAt (seen G true t) 0 P i a c s.kept) t (planAt (table G) (table G (.dig a.n)) P i a c K') () := by
    have o : K'.book.Opens i a ↔ s.kept.book.Opens i a := by simp only [Book.Opens, r.1, List.map_map]; rfl
    have sl : slots call K'.book P.gid i a c.cms = slots call s.kept.book P.gid i a c.cms := by rw [r.1]; rfl
    unfold planAt
    by_cases h : s.kept.book.Opens i a
    · rw [if_pos h, if_pos (o.2 h), sl, slots_congr (g := seen G true t) (g' := table G) fun _ _ _ => rfl]
      exact ⟨by simp only [Kept.planned, r.1]; rfl, r.2⟩
    · rw [if_neg h, if_neg (mt o.1 h)]; exact r
  generalize planAt (seen G true t) 0 P i a c s.kept = K₁ at e ⊢
  generalize planAt (table G) (table G (.dig a.n)) P i a c K' = K₁' at e ⊢
  refine .draw _ fun sd _ => .draw _ fun pad _ => .pure ⟨rfl, ?_, congrArg (· + 1) e.2⟩
  simp only [Kept.shows, Book.bound, Book.due, e.1, dues, dueBy, if_true, List.filterMap_map, List.foldl_filterMap]
  congr 2
  funext T Q
  simp only [comp, show ∀ p, (setD G Q).point P.gid p = Q.point P.gid p from fun _ => rfl]
  by_cases h : i ∈ Q.S.1 ∧ Q.slot i = .inl a.n
  · erw [if_pos h, if_pos h]; cases Q.point P.gid _ <;> rfl
  · erw [if_neg h, if_neg h]

theorem through (T : Tools) (new : Bool) (m : Sim ρ W Low.Ans) (h : ∀ G, worth (fun y s => fixed G (host' new y s))
    (Share.Hop.whole C' stamping false A) (0, fun _ => none) = worth (still (table G)) (Share.Hop.whole C' m false A) ()) :
    (Redraw.game Dig new W.qC (1 / 2 ^ 512)).chance ((relay C' false false stamping).run A) = (stored C' false m false).chance A := by
  have e : Redraw.game (X := Pt ρ W) (S := Dig × Due ρ W) Dig new W.qC (1 / 2 ^ 512) =
      Common.Hop.box (fun _ => unif Dig) (0, fun _ => none) (host new) fun _ => True := by
    unfold Redraw.game; congr 1; funext c s; cases c <;> first | rfl | (simp only [host]; congr)
  have : ∀ c, Countable (Wide ρ W c) := fun c => by cases c <;> infer_instance
  have back (z : Low ρ W) : Sum.elim id Low.s (place z).1 = z ∧ (cells ρ W (place z).1).map (place z).2 = Low.law false z := by
    rcases z with x | _ | _ | _ | _ | _ | _ | _ | _ | _ | _
    · cases x <;> exact ⟨rfl, PMF.map_id _⟩
    all_goals exact ⟨rfl, PMF.map_id _⟩
  rw [e, chance_box, chance_stored, lazy_served, drawn, ← lazy_served, ← T.tables.1 _ _ _ _ _ _ (cells ρ W) (fun z => (place z).1)
    (fun z => (place z).2) _ (LeftInverse.injective fun z => (back z).1) fun z => (back z).2]
  refine congrArg _ (lazy_of_fixed _ fun G => ?_)
  rw [fixed_served, h, fixed_via fun z => noDraw_map _ (noDraw_call _), fixed_still]; rfl
theorem _root_.Rime.Mldsa87.Share.stamps (T : Tools) : Stamps := fun ρ W C' A _ v N hv hN => by
  have one (k) (z : Low ρ W) : Weigh (· matches .ask _) k (lifted z) (profile k) := by
    rcases lifted_cases z with ⟨v, e⟩ | ⟨x, φ, e⟩ | ⟨b, e⟩ <;> rw [e]
    exacts [trivial, ⟨rfl, by unfold profile; omega, fun _ => trivial⟩, weigh_side _ (by unfold profile; omega)]
  have few (z : Low ρ W) : Law.Calls (onBelow (· matches .ask _)) (lifted z) 1 := by
    rcases lifted_cases z with ⟨v, e⟩ | ⟨x, φ, e⟩ | ⟨b, e⟩ <;> rw [e]
    exacts [trivial, ⟨le_rfl, fun _ => trivial⟩, calls_one _]
  have F := few_over (dig := fun _ _ => pure 0) (μ := innerBy lifted) few (fun _ _ => trivial) (fun i S _ lab _ _ => Law.calls_map.2
    (Law.calls_mono (calls_via (c := fun _ => true) (calls_each fun _ => calls_ite (calls_one _) (calls_pure _)) fun z =>
      Law.calls_mono (few z) (show 1 ≤ 1 * true.toNat from le_rfl)) (by simp))) false false
  have h := T.redraws (Pt ρ W) (Dig × Due ρ W) Dig ((relay C' false false stamping).run A) (v.under profile (mine ρ N)) W.qC (1 / 2 ^ 512)
    false (by positivity) (cast (congrArg (Gains.Bounds _ · _) (funext fun c => by cases c <;> rfl)) (relay_gains C' false false stamping A
      (fun b x k => weigh_reads (one k) (fun _ _ _ => weigh_side _ le_rfl) (fun _ _ _ => weigh_side _ le_rfl) false _ x)
      (fun b y k => weigh_hashes (one k) false b y)
      ⟨fun _ _ => calls_reads few .., F.f, F.close, F.plan, fun _ _ _ _ _ => ⟨Nat.zero_le _, fun _ => trivial⟩, F.mask⟩ T hN hv))
  rw [Bool.not_false, through C' A T false _ (before C' A), through C' A T true _ (after C' A)] at h
  exact near_two h
end Rime.Mldsa87.Share.Stamp
