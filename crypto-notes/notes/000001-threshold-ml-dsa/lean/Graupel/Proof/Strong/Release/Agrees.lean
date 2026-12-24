import Graupel.Proof.Strong.Release.AgreesClose
import Graupel.Proof.Strong.Release.Upward
import Graupel.Proof.Top.NumGains
open Common.Hop Graupel.Proof Graupel.Proof.Up Graupel.Reductions
/-! # Graupel: an attempt that the layer guard lists was closed by all honest signers on the same inputs -/
noncomputable section
namespace Graupel.Release.Marks.Above
open Classical Finset Function Common Graupel.Proof.Games Graupel.Proof.Hops.Tool
open Common.Hop (once)
open Graupel.Proof.Hops.Tool.Hyb (val_bind val_map val_sample val_pure)
open Graupel.Proof.Two Graupel.Proof.Two.Up Graupel.Proof.Two.Whole.Wide
open Graupel.Proof.Two.Whole.Wide.Ground (Left Dead drawn empty early left₀ tops leftGame left_fin right_fin does_less)
open Graupel.Proof.Up.Held (added)
open Graupel.Proof.Two.Up.Held (Rosters)
open Graupel.LastMessage (answer_step)
open Graupel.Release.Above (Over)
open scoped ENNReal
variable {E : Two.Sign.Engine} {S : Two.Up.Setup E} {C : Sign.Caps}

/-! ## One request -/
section
variable {G : Ground C S} {s : Memory S} {w : World C S} {L : Book S} {P : Content S → Fin 56 → Bytes → Prop}
theorem Ties.calm {t : Kept C S} (h : Ties G L P t.1.2 t.2) {T : Up.Table E} (e : T.pk.encode = G.κ.table.pk.encode) (x : Whole.Wide.Call C S)
    (opens : ∀ n i a W m, x = .opens n i → s.tries n i ≠ .marked a W m)
    (close : ∀ n i ls a W ρ o l', x = .close n i ls → s.tries n i = .told a W ρ o → ls i ≠ some l') :
    Over G.HR (HG G) strip (fun _ t' => t'.1.1 = t.1.1 ∧ Ties G (closings s x ++ L.1, L.2) P t'.1.2 t'.2)
      (Whole.Wide.answer G.R G.N T x s) t := by
  have none : closings s x = [] := by
    cases x <;> try rfl
    simp only [closings]; split
    exacts [(close _ _ _ _ _ _ _ _ rfl ‹_› ‹_›).elim, rfl]
  rw [none]
  refine h.plain (does_less (answer_step G.R G.N _ _ e x s) ?_)
  rintro (y | y) c
  swap; · trivial
  cases y <;> try trivial
  · obtain ⟨n, i, rfl, c⟩ := c; exact opens _ _ _ _ _ rfl c
  · obtain ⟨n, i, rfl, c, d⟩ := c; exact close _ _ _ _ _ _ _ _ rfl c d
variable (G) in
/-- Each try that picked its challenge has a noted point, and the commitments give each noted point. -/
def Pinned (s : Memory S) (w : World C S) (l : List (Note S)) : Prop := Noted s l ∧ ∀ n ∈ l, Spots G w.lots n.1 n.2.2.1 n.2.2.2
theorem Ties.step (z : G.Inv s w) (pin : Pinned G s w L.2) {γ} (h : Ties G L (Spots G w.lots) w.toLate (γ, (G.right w).2))
    (x : Whole.Wide.Call C S) : Over G.HR (HG G) strip (fun _ t' => t'.1.1 = G.κ.table ∧ Ties G (closings s x ++ L.1, L.2)
      (fun W i y => Spots G w.lots W i y ∨ (Clean G w.lots W i → Spots G t'.1.2.lots W i y)) t'.1.2 t'.2)
      (Whole.Wide.answer G.R G.N G.T x s) ((G.κ.table, w.toLate), γ, (G.right w).2) := by
  by_cases one : ∃ n i a W m, x = .opens n i ∧ s.tries n i = .marked a W m
  · obtain ⟨n, i, a, W, m, rfl, T⟩ := one
    rw [Whole.Wide.answer, T]
    exact .map (h.opens z T)
  by_cases two : ∃ n i ls a W ρ o l', x = .close n i ls ∧ s.tries n i = .told a W ρ o ∧ ls i = some l'
  · obtain ⟨n, i, ls, a, W, ρ, o, l', rfl, T, hl⟩ := two
    obtain ⟨p, noted⟩ := pin.1 n i W ρ (by rw [T]; rfl)
    rw [Whole.Wide.answer, closings, T, hl]
    exact .map ((h.close names z T hl noted (pin.2 _ noted)).mono fun _ _ u => ⟨u.1, u.2.weaken [] fun _ _ _ _ _ => .inl⟩)
  exact (Ties.calm (t := ((G.κ.table, w.toLate), γ, (G.right w).2)) (T := G.T) h rfl x (fun _ _ _ _ _ a b => one ⟨_, _, _, _, _, a, b⟩)
    fun _ _ _ _ _ _ _ _ a b c => two ⟨_, _, _, _, _, _, _, _, a, b, c⟩).mono fun _ _ u => ⟨u.1, u.2.weaken [] fun _ _ _ _ _ => .inl⟩
theorem Ties.errors {R N} {g : (z : Cells C E) → z.Ans S} {κ e e' l n}
    (h : Ties ⟨R, N, g, κ, e⟩ ([], []) (fun _ _ _ => False) l n) : Ties ⟨R, N, g, κ, e'⟩ ([], []) P l n :=
  ⟨⟨h.follows.key, h.follows.keys, h.follows.mirror⟩, fun _ _ _ _ _ _ v => let ⟨_, m, _⟩ := h.signed _ _ _ _ _ _ v; (nomatch m),
    fun τ y v => let ⟨_, _, _, _, _, _, _, _, u⟩ := h.named τ y v; u.elim,
    fun _ v => let ⟨_, m, _⟩ := mem_freed.1 (h.freed v); (nomatch m)⟩
end

/-! ## The two games at a fixed table -/
section
variable (R : Rosters S) (N : Links S) (g : (z : Cells C E) → z.Ans S) (H : ℕ)
def leftTop := ((Ground.padded R N).under (middle R N C H) g).under (control R N C) fun e => e.elim
def sums := (drawn g).under (holders R C H given) fun z => g (.inr (.inl z))
def guardBox := (sums R g H).under (guard R) fun e => e.elim
def rightTop := ((guardBox R g H).under (toHanded R N C Sign.Output) fun z => g (.inr (.inr z))).under
  (Reductions.control R N C Sign.Output) fun e => e.elim
end
variable (G : Ground C S) (H : ℕ)
theorem guard_host (x s F) : avg ((guardBox G.R G.g H).host x s) F = avg (watching G x s) F :=
  (avg_under ..).trans ((val_map ..).trans ((val_guarding G.top G.R s.1.1 (fun x => G.PR (.inl x)) (fun z u F =>
    (val_call G.PR (Sum.inl (Held.Ask.sum (.ora z) 0 0)) (fun a t => F (a, t)) u).symm.trans (G.ora_any ..)) ..).trans (Hyb.avg_map ..).symm))
theorem step_left (x T s L t F) : avg ((leftTop G.R G.N G.g H).host x (((T, s), L), t)) F = Hop.val G.HL
    (fun r t => F (r.1.1, ((T, r.1.2), closings s x ++ L.1, r.2 ++ L.2), t)) (answering G.R G.N (added T (s.e.getD 0)) x s) t :=
  (avg_under ..).trans (val_map ..)
theorem step_right (x T s t F) : avg ((rightTop G.R G.N G.g H).host x ((T, s), t)) F =
    Hop.val (HG G) (fun r t => F (r.1, (T, r.2), t)) (Whole.Wide.answer G.R G.N (added T (s.e.getD 0)) x s) t := by
  have e : Up.beside (fun e : Empty => e.elim) ((guardBox G.R G.g H).under (toHanded G.R G.N C Sign.Output)
      fun z => G.g (.inr (.inr z))).host = HG G := by
    funext y t
    rcases y with x | e
    swap; · exact e.elim
    refine Sign.Once.pmf_ext fun F => (avg_under ..).trans ((val_map ..).trans ?_)
    rw [show (guardBox G.R G.g H).host = watching G from funext₂ fun x s => Sign.Once.pmf_ext (guard_host G H x s)]
    exact (Hyb.avg_map (lawWith (PG G) (imitating G.R G.N t.1.1 x t.1.2) t.2) (fun r => (r.1.1, (t.1.1, r.1.2), r.2)) F).symm
  exact (avg_under ..).trans ((val_map ..).trans (congrArg (Hop.val · _ _ _) e))
variable (R : Rosters S) (N : Links S) (g : (z : Cells C E) → z.Ans S)
theorem first_right (F) : avg (rightTop R N g H).first F = avg (fixed (tops g) (start E)) fun κ => avg (unif _) fun a =>
    let y := R.targets.shared (S.whole κ) a; let T := Up.Sums.tableOf (tops g) κ.table.toPublic
    F ((T.toPublic, y.1), (T, empty none), (T, early 0), (κ, ⟨0, [], fun _ => none, fun _ => none, []⟩), (κ, .start, y.2), []) := by
  refine (first_under ..).trans ((first_under ..).trans ((first_under ..).trans ((first_under ..).trans
    ((congrArg (avg · _) (first_on ..)).trans ((avg_pure ..).trans ((val_map ..).trans ?_))))))
  refine (val_bind ..).trans ((val_via (fun _ _ => law_side ..) ..).trans (congrArg _ (funext fun κ => ?_)))
  refine (val_bind ..).trans ((val_sample ..).trans (congrArg _ (funext fun a => (val_pure ..).trans ((val_pure ..).trans ?_))))
  let G : Ground C S := ⟨R, N, g, κ, 0⟩
  have read (z : Sign.Top) (s) (F : z.Ans E → _ → ℝ≥0∞) : Hop.val (Up.beside G.own (guardBox R g H).host) F
      (call (Sum.inl (Held.Ask.sum (.ora z) 0 0))) s = F (tops g z) s :=
    (val_call _ (Sum.inl (Held.Ask.sum (.ora z) 0 0)) ..).trans ((guard_host G H ..).trans ((Hyb.avg_map ..).trans
      ((val_call G.PR (Sum.inl (Held.Ask.sum (.ora z) 0 0)) (fun a t => F a (s.1, t)) _).symm.trans (G.ora_any ..))))
  exact (val_bind ..).trans ((read ..).trans ((val_bind ..).trans ((read ..).trans ((val_bind ..).trans ((read ..).trans
    ((val_pure ..).trans (val_pure ..)))))))
theorem fin_left (o s L) (t : Left C S) : (leftTop R N g H).fin o ((s, L), t) = (Ground.leftBox R N g H (fun a _ _ => a)
    (against (freed R N t.1.1 (added t.1.1.table t.1.2.1.1.e) L))).fin (o, s.2.log) t := val_pure ..
theorem fin_right (o s l γ t) : (rightTop R N g H).fin o (s, l, γ, t) =
    (Ground.rightBox R N g H (fun a _ _ => a) (against γ.2.freed)).fin (o, []) (l, t) := by
  refine (val_pure ..).trans ((val_pure ..).trans ((val_pure ..).trans ?_))
  exact Eq.symm ((val_pure ..).trans rfl)
theorem last_le (o s L κ e b b' n t t' d W P T l γ rd) (sub : Seen.freed γ.2 ⊆ freed R N κ (added κ.table e) L) (nd : rd.Nodup) :
    (leftTop R N g H).fin o ((s, L), (κ, (⟨e, b, n, t⟩, d), W), P) ≤
      (rightTop R N g H).fin o (s, (T, l), γ, (κ, ⟨e, b', n, t'⟩, d), rd) := by
  refine ((fin_left ..).trans (left_fin ..)).trans_le (le_of_le_of_eq ?_ ((fin_right ..).trans (right_fin ..)).symm)
  split_ifs with c c'
  exacts [against_le _ sub _ _ _ _, (c' ⟨⟨c.1.1, c.1.2.1⟩, nd⟩).elim, zero_le, le_rfl]
theorem leaves_fst {Q α β : Type} {V : Q → Type} {p : Prog Q V (α × β)} {P} (h : Leaves P (Prod.fst <$> p)) :
    Leaves (fun r => P r.1) p := by
  induction p with
  | ret a => exact h
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => exact fun r => ih r (h r)
theorem top_le (A) : (leftTop R N g H).worth A ≤ (rightTop R N g H).worth A := by
  refine Fix.le (leftTop R N g H) (rightTop R N g H) (fun X Y => ∃ (κ : Up.Keys E) (γ : Up.Keys E × Seen S),
    (∃ a, let d := (R.targets.shared (S.whole κ) a).2
      X = (((κ.table, empty none), [], []), left₀ κ d) ∧ Y = ((κ.table, empty none), (κ.table, early 0), γ, (κ, .start, d), []) ∧
      Ties ⟨R, N, g, κ, 0⟩ ([], []) (fun _ _ _ => False) (early 0) (γ, (κ, .start, d), [])) ∨
    ∃ e s w L, let G : Ground C S := ⟨R, N, g, κ, e⟩; X = (((κ.table, s), L), G.left w) ∧
      Y = ((κ.table, s), (κ.table, w.toLate), γ, (G.right w).2) ∧ G.Inv s w ∧ Pinned G s w L.2 ∧
      Ties G L (Spots G w.lots) w.toLate (γ, (G.right w).2))
    (fun X => Dead R N X.2 ∨ C.tries < (Whole.Wide.opened N X.1.1.2.log).ncard) ?_ ?_ ?_ ?_ ?_ A
  · intro x s d r m
    obtain ⟨u, mu, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
    let G : Ground C S := ⟨R, N, g, s.2.1.1, 0⟩
    have := kept_law (H := G.HL) (P := fun t => Dead R N s.2 → Dead R N t) (P' := fun r => s.1.1.2.log ⊆ r.2.1.2.log)
      (fun y t e r m d => G.stay y t (e d) r m) (Commit.leaves_then (P := fun r => s.1.1.2.log ⊆ r.1.2.log)
        (leaves_fst (answering_fst R N _ x s.1.1.2 ▸ Ground.answer_log R N _ x s.1.1.2)) fun _ k => k) s.2 id u mu
    exact d.imp this.1 fun l => l.trans_le (Set.ncard_le_ncard (fun _ ⟨e, m, v⟩ => ⟨e, this.2 m, v⟩) (Set.toFinite _))
  · exact fun o ⟨⟨s, L⟩, t⟩ d => (fin_left ..).trans ((left_fin ..).trans (if_neg fun c => d.elim c.2 c.1.2.2.not_gt))
  · intro F F' le _
    refine ((first_under ..).trans ((congrArg _ (funext fun _ => val_map ..)).trans ((first_under ..).symm.trans (Ground.left_first R N g H
      (fun a _ _ => a) (against []) fun y => F (y.1, (y.2.1, [], []), y.2.2))))).trans_le (le_of_le_of_eq ?_ (first_right ..).symm)
    refine avg_le_avg fun κ m => avg_le_avg fun a _ => ?_
    simp only [Ground.start_table g m]
    exact le _ _ _ ⟨κ, _, .inl ⟨a, rfl, rfl, ⟨rfl, rfl, .start⟩, nofun, nofun, List.nil_subset _⟩⟩
  · rintro x _ _ F F' ⟨κ, γ, ⟨a, rfl, rfl, tie⟩ | ⟨e, s, w, L, rfl, rfl, z, pin, tie⟩⟩ le zero
    · let G : Ground C S := ⟨R, N, g, κ, 0⟩
      have none : closings (C := C) (empty none : Memory S) x = [] := by cases x <;> rfl
      have plain (T) : answering R N T x (empty .none) = (·, []) <$> Whole.Wide.answer R N T x (empty .none) := by cases x <;> rfl
      refine (step_left G H ..).trans_le (le_of_le_of_eq ?_ (step_right G H ..).symm)
      rw [none, plain, val_map]
      refine le_trans (Ground.before G _ x (F' := fun r t => ⨅ γ', ⨅ _ : Ties G ([], []) (fun _ _ _ => False) t.1.2 (γ', t.2),
        F' (r.1, (κ.table, r.2), t.1, γ', t.2)) (fun r => le_iInf₂ fun γ' u => le _ _ _ ⟨κ, γ', .inl ⟨a, rfl, rfl, u⟩⟩)
        (fun r e => le_iInf₂ fun γ' u => le _ _ _ ⟨κ, γ', .inr ⟨e, _, _, _, rfl, rfl, Ground.inv_start ⟨R, N, g, κ, e⟩ _ a,
          ⟨nofun, fun _ m => (List.not_mem_nil m).elim⟩, u.errors⟩⟩) _) ?_
      exact Ties.calm (t := ((κ.table, early 0), γ, (κ, .start, _), [])) (T := added κ.table 0) (s := empty .none) tie rfl x (fun _ _ _ _ _ _ e => nomatch e)
        (fun _ _ _ _ _ _ _ _ _ e => nomatch e) _ _ fun r t u => iInf₂_le t.2.1 (by rw [none] at u; exact u.2)
    let G : Ground C S := ⟨R, N, g, κ, e⟩
    refine (step_left G H ..).trans_le (le_of_le_of_eq ?_ (step_right G H ..).symm)
    rw [z.ran.errors]
    let Y (r : x.Reply × Memory S) (t : Ground.Right C S) := ⨅ γ', ⨅ _ : Ties G (closings s x ++ L.1, L.2)
      (fun W i y => Spots G w.lots W i y ∨ (Clean G w.lots W i → Spots G t.1.2.lots W i y)) t.1.2 (γ', t.2),
      F' (r.1, (κ.table, r.2), t.1, γ', t.2)
    refine le_trans (avg_le_avg fun r m => (if_pos (left_keeps pin.1 x _ r m)).ge) (le_trans (sim_answering names z x
      (fun r t => if Steady G w.lots t.1.2.2.1 ∧ Noted r.1.2 (r.2 ++ L.2) then
        F (r.1.1, ((κ.table, r.1.2), closings s x ++ L.1, r.2 ++ L.2), t) else 0) (fun r => Y r.1) (fun r w' ⟨p, new⟩ => ?_)
      fun r t d => (congrArg (ite _ · 0) (zero _ _ (.inl d))).trans (ite_self 0)) ?_)
    swap
    · refine ((val_map G.HR Y _ Prod.fst _).symm.trans (congrArg (Hop.val G.HR Y · (G.right w)) (answering_fst ..))).trans_le ?_
      exact tie.step z pin x _ _ fun r t u => iInf₂_le t.2.1 u.2
    split_ifs with b
    swap; · exact zero_le
    by_cases a : G.Alive r.1.2 w'
    · have keeps := (b.1.2 a.2.1 z.sealed.apart).1
      have z' := p a
      refine le_iInf₂ fun γ' u => le _ _ _ ⟨κ, γ', .inr ⟨e, r.1.2, w', _, rfl, rfl, z',
        ⟨b.2, fun n m => (List.mem_append.1 m).elim (new n) fun m => (pin.2 n m).keeps keeps⟩,
        u.weaken r.2 fun W i k y c => Or.rec (·.keeps keeps) fun v => v fun j bad h y o => ?_⟩⟩
      obtain ⟨⟨_, _⟩, sent⟩ := Option.isSome_iff_exists.1 (z'.padded.content _ _ _ _ c).1
      exact z'.clean_w names (z'.alive.1 _ (z'.padded.sent _ _ _ _ sent).1) bad h y (keeps.opened _ _ _ o)
    · refine (zero _ _ ?_).trans_le zero_le
      by_contra n
      simp only [Dead, not_or, not_not, not_lt] at n
      exact a ⟨n.1.2, n.1.1, n.2⟩
  · rintro o _ _ ⟨κ, γ, ⟨a, rfl, rfl, tie⟩ | ⟨e, s, w, L, rfl, rfl, z, -, tie⟩⟩
    exacts [last_le H R N g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ tie.freed .nil,
      last_le H R N g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ tie.freed z.drawn.once]
theorem _root_.Graupel.Release.Marks.agrees : Agrees := fun C H E S R N A _ => by
  have := @Ground.cells_countable E S C
  have : IsEmpty (Reductions.control R N C Sign.Output).Z := inferInstanceAs (IsEmpty Empty)
  have : IsEmpty (control R N C).Z := inferInstanceAs (IsEmpty Empty)
  simp only [← chance_comp]
  let p := Ground.leftPart C R N H (fun (a : Sign.Output) _ _ => a) (against [])
  let p' := Ground.notedPart C H R N
  refine compare' (Part.bare (Γ := (middle R N C H).comp (Up.Pad.ideal (pads R N))) ⟨p.e, p.m, p.inj, p.law⟩ _)
    (Part.bare (Γ := (toHanded R N C Sign.Output).comp ((guard R).comp ((holders R C H given).comp (once Draws.dist false))))
      ⟨p'.e, p'.m, p'.inj, p'.law⟩ _) A A fun g => ?_
  have none {W : Empty → Type} (f : (e : Empty) → W e) : f = fun e => e.elim := funext fun e => e.elim
  convert top_le H R N g A using 2
  · exact (fix_comp ..).trans (congrArg₂ (Fix.under · _ ·) ((fix_comp ..).trans (congrArg (Fix.under · _ _)
      (congrArg _ (none _)))) (none _))
  · exact (fix_comp ..).trans (congrArg₂ (Fix.under · _ ·) ((fix_comp ..).trans (congrArg (Fix.under · _ _)
      ((fix_comp ..).trans (congrArg₂ (Fix.under · _ ·) (fix_comp ..) (none _))))) (none _))
end Graupel.Release.Marks.Above
