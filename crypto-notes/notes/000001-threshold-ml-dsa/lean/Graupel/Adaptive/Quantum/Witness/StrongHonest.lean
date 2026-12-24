import Graupel.Adaptive.Quantum.Witness.StrongGames
import Graupel.Witness.Strong.Release.Honest
/-! # The strong forms under adaptive corruption: a lucky honest run ends with a valid signature that is excused -/
noncomputable section
namespace Graupel.Adaptive.Strong.Control
open Classical Finset Function Common Common.Threshold Graupel.Control Graupel.Live Graupel.Adaptive.Control Graupel.Adaptive.Strong.Split
open Graupel.Control.Trace (host openingMarked)
open Graupel.OneMore.Up (Fine)
open Graupel.Release.Marks.Up (pointVal)
variable {E : Evaluator} {F : Primitives E} {T N : ℕ} {α : Type} {t : Task} {I : Finset Attempt} {msg : Bytes}
attribute [local irreducible] Proof.Signer.least offsetPoint firstGood

/-! ## The static run -/
section
variable {g : (z : Oracle) → z.Ans}
variable (g t I msg) in
/-- All signers released one attempt on the same inputs and bodies, and a valid candidate lies at its point. -/
def Signed (pub : Table) (y : ByAttempt Sig × Graupel.Control.Conf F T N × List Mark) : Prop := let w := y.2.1.log
  ∃ rid view x o v z a s, Shape pub ∅ 1024 (Asked T N pub.pk t rid I msg t.signers) w ∧ y.1 a = some s ∧ z.1.attempt = a ∧
    Fine (fun y => g (.H y)) pub.pk msg s ∧
    pointVal g pub.A (digestOf g pub.pk msg) t.signers rid x o a = some (Release.Marks.Up.spot g pub.pk msg s) ∧
    ∀ j ∈ t.signers, Release.Released F T N (y.2.2.map (·.1)) w (view, o, v) z j (request T N pub.pk t rid I msg) ∧
      Graupel.bodiesOf F T N w j rid = some x ∧ w.Started j 1 (.sign (request T N pub.pk t rid I msg)) ∧
      ∃ u, Event.step (S := Graupel.scheme F T N) j 1 (.inr (Input.openers o)) (Output.valueShares u) [] ∈ w.events
theorem sure_signed (one : 0 < T) (many : T ≤ #t.signers) (good : ∀ j ∈ t.signers, j.val < N) (any : I.Nonempty) (has : ∀ a ∈ I, t.Has a)
    (most : N ≤ 128) (alike : E.Alike) {κ : Graupel.Keys} (key : κ.table.t = _root_.Common.image κ.table.A κ.s) (a₀ K) :
    Sure g ((firstRounds F T N κ.table.pk t I msg).serve host ((dealtBy F T N κ a₀ K).start F ∅, [])) fun y =>
      (∃ a, Lucky F g κ t y.1 y.2.1 a) → Proof.Two.Up.Setup.Exact (setup E T N ∅) κ.below →
        Sure g ((lastRound F T N κ.table.pk t y.1).serve host y.2) (Signed t I msg g κ.table) := by
  have few : #(∅ : Finset Party) < T := one
  replace good j m : j.val < N ∧ j ∉ (∅ : Finset Party) := ⟨good j m, notMem_empty j⟩
  obtain ⟨j₀, m₀⟩ : t.signers.Nonempty := card_pos.1 (by omega)
  let D := dealtBy F T N κ a₀ K
  refine Sure.mono (Trace.noted_up (l := []) (Plays.lift ((plays_first (msg := msg) D few many good any has).and
    (Trace.plays_shows few many good any has D)) .start)) ?_
  rintro ⟨r, w, l⟩ ⟨⟨h, shows⟩, held, -⟩ ⟨a, luck⟩ exact
  dsimp only at h shows held luck exact ⊢
  rcases h with failed | ⟨view', kept, told⟩
  · obtain ⟨_, -, _, -, _, _, _, live, -⟩ := luck
    obtain ⟨_, run, -⟩ := (live j₀ m₀).2
    cases run.symm.trans (failed.2 j₀ m₀).2.1
  obtain ⟨filed, view, x, o, sh, at', first⟩ := shows ⟨_, _, told⟩
  have marks : Graupel.Control.Noted g (lastRound F T N κ.table.pk t r) w (l.map (·.1)) fun r =>
      ∃ z : Context × Context, z.1.attempt = a ∧ ∀ j ∈ t.signers, (j, 1, z) ∈ r.2.2 :=
    Graupel.Control.Noted.bind ((noted_at told held few most many good exact alike luck).and
      (Plays.lift (P := fun _ => True) (sure_all _ fun _ => trivial) held)) fun _ ⟨got, _, kept, _⟩ =>
      Sure.mono (Plays.lift (P := fun _ => True) (sure_all _ fun _ => trivial) kept) fun _ u =>
        got.imp fun _ v => ⟨v.1, fun j m => u.2.2 (v.2 j m)⟩
  refine Sure.mono ((Trace.lift ((Trace.plays_signed few many good told most exact alike key luck sh).and (plays_filed _ w filed)) l).and
    (Trace.noted_up marks)) ?_
  rintro ⟨σ, w', l'⟩ ⟨⟨⟨sh', grows, third, live, y, pick, s, hs, fine, same⟩, -, keep⟩, z, att, got⟩
  refine ⟨r.rid, view, x, o, r.values, z, a, s, sh', hs, att, fine, same ▸ at' a y pick, fun j m => ?_⟩
  obtain ⟨b, ⟨_, _, s⟩, ⟨_, _, _, n, n'⟩, _, second⟩ := first j m
  obtain ⟨_, last⟩ := third j m
  exact ⟨⟨⟨⟨a, live⟩, 1, _, _, ⟨_, _, grows s⟩, ⟨_, _, _, grows n, n'⟩, grows second, last⟩, 1, ⟨_, _, grows s⟩, got j m⟩,
    keep _ _ _ b, ⟨_, _, grows s⟩, _, grows second⟩
end

/-! ## The relay, in both directions -/
variable {g : (z : Query) → z.Ans}
theorem code_up {p : Code E α} {keys P} (h : Sure g (p.via (Adaptive.answers F keys)) P) :
    Sure (oraOf g) (p.via (primitives (Adaptive.Control.keyed F (prfOf g)) keys)) P :=
  (sure_via (g := Graupel.Control.answers (Adaptive.Control.keyed F (prfOf g)) (oraOf g) keys) (by rintro (_ | _ | _) _ _ _ <;> rfl)).2
    ((sure_via (by rintro (_ | _ | _) _ _ _ <;> rfl)).1 h)
theorem move_up (x) (c : Adaptive.Control.Conf F T N) (P)
    (h : Sure g ((relay' x).serve (model F T N).answer c) fun y => P (y.1, down (prfOf g) y.2)) :
    Sure (oraOf g) ((Graupel.model (Adaptive.Control.keyed F (prfOf g)) T N).answer x (down (prfOf g) c)) P := by
  cases x with
  | oracle z => exact h
  | corrupt i => exact (congrArg P (if_neg fun c => c.1)).mpr h
  | ideal _ x => exact x.elim
  | step i run x =>
    replace h := sure_bind.1 h
    change Sure g ((model F T N).answer (Move.step (S := scheme F T N) i run x) c) _ at h
    rw [Model.answer]
    erw [Model.answer.eq_2] at h
    have same : (¬ (down (prfOf g) c).log.Corrupt i ∧ (Graupel.model (Adaptive.Control.keyed F (prfOf g)) T N).allows (down (prfOf g) c).log i run x ∧
        (x.isLeft → ∀ t, ¬ (down (prfOf g) c).log.Started i run t)) ↔
        ¬ c.log.Corrupt i ∧ (model F T N).allows c.log i run x ∧ (x.isLeft → ∀ t, ¬ c.log.Started i run t) := by
      rw [(alike (prf := prfOf g)).corrupt, (alike (prf := prfOf g)).started]; exact and_congr_right fun _ => and_congr_left fun _ => allows_down
    by_cases ok : ¬ c.log.Corrupt i ∧ (model F T N).allows c.log i run x ∧ (x.isLeft → ∀ t, ¬ c.log.Started i run t)
    swap; · erw [if_neg ok] at h; rw [if_neg (mt same.1 ok)]; exact h
    erw [if_pos ok] at h; rw [if_pos (same.2 ok)]
    refine sure_bind.2 fun b m => sure_bind.2 ((sure_aside fun _ => rfl).2 ?_)
    have v : Sure g ((onOracles _).serve _ () >>= _) _ := h b m
    have u := (sure_aside fun _ => rfl).1 (sure_bind.1 v)
    have fin (y : Output × List (Threshold.Note types)) (s : State E) (h') : down (prfOf g) (⟨c.log.add (.step i run x y.1 y.2),
        @update _ _ (fun a b => propDecidable (a = b)) c.state i (s, h'), ()⟩ : Adaptive.Control.Conf F T N) =
        ⟨(down (prfOf g) c).log.add (.step i run x y.1 y.2), @update _ _ (fun a b => propDecidable (a = b)) (down (prfOf g) c).state i s, ()⟩ := by
      unfold Adaptive.Control.down; congr 1
      exact fst_update (i := fun a b => propDecidable (a = b)) c.state i s h'
    revert u
    show Sure _ ((input (c.state i).1.secrets x).elim _ _) _ → Sure _ ((input (c.state i).1.secrets x).elim _ _) _
    cases input (c.state i).1.secrets x with
    | none => exact fun u => (congrArg (fun v => P (some (Output.refused, []), v)) (fin (.refused, []) (c.state i).1 (c.state i).2)).mp u
    | some x' => exact fun u => sure_map.2 ((code_up (sure_map.1 u)).mono fun y q =>
        (congrArg (fun v => P (some (y.1, notes y.1), v)) (fin (y.1, notes y.1) y.2 ((c.state i).1 :: (c.state i).2))).mp q)
/-- The static state with the record. -/
abbrev below (g : (z : Query) → z.Ans) (c : Adaptive.Control.Conf F T N × List Mark) := (down (prfOf g) c.1, c.2)
theorem marked_iff (x) (c : Adaptive.Control.Conf F T N × List Mark) (P) : Sure (oraOf g) (host x (below g c)) P ↔
    Sure g ((relay' x).serve (answer F T N) c) fun y => P (y.1, below g y.2) := by
  have u (Q) : Sure (oraOf g) ((Graupel.model (Adaptive.Control.keyed F (prfOf g)) T N).answer x (down (prfOf g) c.1)) Q ↔ _ :=
    ⟨move_down x c.1 Q, move_up x c.1 Q⟩
  refine sure_map.trans ((u _).trans ?_)
  cases x with
  | oracle z => rfl
  | corrupt i => rfl
  | ideal _ x => exact x.elim
  | step i run x =>
    refine sure_bind.trans (.trans (iff_of_eq (congrArg _ (funext fun y => ?_))) (sure_bind.trans sure_map).symm)
    exact congrArg (fun l => P (y.1, _, Release.Marks.marked _ _ _ _ l ++ c.2)) (entries_down (i, run, x) y.1 c.1)
theorem relay_iff (p : Graupel.Control.Player (Adaptive.Control.keyed F (prfOf g)) T N α) : ∀ (c : Adaptive.Control.Conf F T N × List Mark) (P),
    Sure (oraOf g) (p.serve host (below g c)) P ↔ Sure g ((p.via relay').serve (answer F T N) c) fun y => P (y.1, below g y.2) := by
  induction p with
  | ret a => exact fun _ _ => .rfl
  | draw q k ih => exact fun c P => forall₂_congr fun b _ => ih b c P
  | ask x k ih => exact fun c P => sure_bind.trans ((marked_iff x c _).trans
      (.trans (iff_of_eq (congrArg _ (funext fun y => propext (ih y.1 y.2 P)))) (sure_serve_bind (p := relay' x) (f := fun r => (k r).via relay')).symm))
theorem relay_first {prf} (pk) : (firstRounds (Adaptive.Control.keyed F prf) T N pk t I msg).via relay' =
    Adaptive.Control.lifted F T N (firstRounds F T N pk t I msg) := by
  have r := @relay_round E F T N prf; have r' := @relay_requested E F T N prf; have r'' := @relay_asks E F T N
  have u (r j a) : (unmask r j a : Code E _).via (primitives (Adaptive.Control.keyed F prf) fun _ => 0) =
      (unmask r j a).via (primitives F fun _ => 0) := by unfold unmask; cases (openersIn (r j)).2.1 a <;> rfl
  have d (pk msg) : (digest shake pk msg : Code E _).via (primitives (Adaptive.Control.keyed F prf) fun _ => 0) =
      (digest shake pk msg).via (primitives F fun _ => 0) := rfl
  have o (S rid a L r) : (openAll S (fun j o => oracle (E := E) (.wCommit rid a j o)) L r).via
      (primitives (Adaptive.Control.keyed F prf) fun _ => 0) = (openAll S (fun j o => oracle (.wCommit rid a j o)) L r).via (primitives F fun _ => 0) := by
    simp only [openAll, Hop.via_map, via_each, via_ite]; rfl
  have p (A μ w) : (pickOffset A μ w : Code E _).via (primitives (Adaptive.Control.keyed F prf) fun _ => 0) =
      (pickOffset A μ w).via (primitives F fun _ => 0) := by
    simp only [pickOffset, Hop.via_bind, Hop.via_map, via_each]; rfl
  simp only [Adaptive.Control.lifted] at r r' r''
  simp only [firstRounds, Adaptive.Control.lifted, Hop.via_bind, Hop.via_pure, r, r', r'', via_each, via_ite, u, d, o]
  refine bind_congr fun _ => bind_congr fun _ => bind_congr fun _ => congrArg (· >>= _) (congrArg (fun x => Prog.via _ (asks F T N x))
    (congrArg _ (funext fun a => if_congr Iff.rfl (bind_congr fun y => ?_) rfl)))
  cases y
  · rfl
  · exact (Hop.via_map ..).trans ((congrArg _ (p ..)).trans (Hop.via_map ..).symm)
theorem relay_last {prf} (pk r) : (lastRound (Adaptive.Control.keyed F prf) T N pk t r).via relay' =
    Adaptive.Control.lifted F T N (lastRound F T N pk t r) := by
  have r := @relay_round E F T N prf; have r'' := @relay_asks E F T N
  simp only [Adaptive.Control.lifted] at r r''
  simp only [lastRound, Adaptive.Control.lifted, Hop.via_bind, r, r'']

/-! ## Corruptions after the run -/
theorem falls_keep : ∀ (l : List Party) (s : Adaptive.Control.Conf F T N × List Mark),
    Sure g ((Adaptive.Control.falls F T N l).serve (answer F T N) s) fun r => r.2.2 = s.2
  | [], _ => rfl
  | _ :: l, _ => sure_bind.2 (sure_map.2 (sure_pure.2 ((sure_serve_bind (p := Adaptive.Control.falls F T N l)).2
      ((falls_keep l _).mono fun _ e => e))))
theorem excused_after {C : Finset Party} (few : #C < T) (many : T ≤ #t.signers) (good : ∀ j ∈ t.signers, j.val < N) {pub σ}
    {c : Adaptive.Control.Conf F T N} {l} (whole : Traced g (c, l)) (h : Signed t I msg (oraOf g) pub (σ, below g (c, l))) :
    Sure g ((Adaptive.Control.falls F T N C.toList).serve (answer F T N) (c, l)) fun r =>
      Sure g (validExcused F T N msg r.2.2 (σ, ∀ j ∈ C, (r.1 j).isSome) r.2.1) id := by
  obtain ⟨rid, view, x, o, v, z, a, s, sh, hs, att, fine, pt, all⟩ := h
  refine (((unnoted (real_falls few sh) l).and (falls_keep _ _)).and (Traced.serve _ _ whole)).mono ?_
  rintro ⟨r, c', l'⟩ ⟨⟨⟨fell, served⟩, same⟩, whole'⟩
  obtain rfl : l = l' := same.symm
  dsimp only at fell served whole' sh all hs ⊢
  have sh' := fell.shape sh
  have up {e} (m : e ∈ c.log.events) : e ∈ c'.log.events := fell.events ▸ List.mem_append_right _ m
  have pub' : c'.log.pub = pub := sh'.pub
  have honest (k j) : (model F T N).Honest c'.log k j ↔ j ∉ C := by rw [(alike (prf := prfOf g)).honest]; exact honest_iff sh' k j
  have did j (m : j ∈ t.signers) : Released F T N (l.map (·.1)) c'.log (view, o, v) z j (request T N pub.pk t rid I msg) := by
    obtain ⟨⟨u, ρ, _, _, ⟨_, _, a₁⟩, ⟨_, _, _, a₂, n⟩, a₃, a₄⟩, ρ', ⟨_, _, a₅⟩, e⟩ := released_down ▸ (all j m).1
    exact ⟨⟨u, ρ, _, _, ⟨_, _, up a₁⟩, ⟨_, _, _, up a₂, n⟩, up a₃, up a₄⟩, ρ', ⟨_, _, up a₅⟩, e⟩
  have free : ReleasedOn F T N c'.log l (request T N pub.pk t rid I msg) o a z := ⟨view, v, att,
    many.trans (card_le_card fun i n => mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, good i n⟩, .inl (did i n)⟩), fun i n _ => did i n⟩
  obtain ⟨j, m, least⟩ := exists_min_image (t.signers \ C) id (sdiff_nonempty.2 fun sub => (few.trans_le many).not_ge (card_le_card sub))
  obtain ⟨-, bodies, ⟨_, _, began⟩, _, second⟩ := all j (mem_sdiff.1 m).1
  have plain : clean F T N c' = ⟨c.log, c'.state, ()⟩ := by
    have none : c.log.events.filter (isStep F T N) = c.log.events := List.filter_eq_self.2 fun
      | .step .., _ => rfl | .corrupt i, u => (none_corrupt sh i u).elim
    unfold clean
    rw [fell.events, fell.pub, List.filter_append, none, List.filter_eq_nil_iff.2 fun _ u => by
      obtain ⟨_, -, rfl⟩ := List.mem_map.1 u; exact Bool.false_ne_true]
    rfl
  have bodies' : bodiesOf F T N c'.log j rid = some x := by rw [← bodies_clean (prf := prfOf g), plain]; exact bodies
  have inside : spot g pub.pk msg s ∈ pickedVal F T N g c'.log l ⟨pub.pk, committee T N⟩ msg := by
    refine List.mem_flatten.2 ⟨_, List.mem_map_of_mem (up (step_down.1 second)), ?_⟩
    simp only [eventPoints, Mirroring.requestOf_eq (once_of whole') (up (step_down.1 began)) rfl, bodies', Option.elim]
    refine List.mem_filterMap.2 ⟨a, List.mem_finRange _, (if_pos ⟨rfl, rfl, ⟨z, free⟩, ⟨(mem_sdiff.1 m).1, (honest ..).2 (mem_sdiff.1 m).2⟩,
      fun i u => least i (mem_sdiff.2 ⟨u.1, (honest ..).1 u.2⟩)⟩).trans ?_⟩
    rw [pub']; exact pt
  have excused : Excused F T N c'.log l ⟨pub.pk, committee T N⟩ msg s.ct := fine.1.2.symm ▸ excused_of whole' inside
  have safe : (model F T N).Protects c'.log true ⟨pub.pk, committee T N⟩ := alike.protects.2
    (protects (w := down (prfOf g) c') sh' few (by rintro _ _ _ _ _ (⟨-, u⟩ | ⟨-, u⟩) <;> cases u))
  refine sure_map.2 ((sure_each (P := fun b (ok : Prop) => b = a → ok) fun b => ?_).mono fun ok u => ⟨served, a, u a rfl⟩)
  by_cases e : b = a
  swap; · exact sure_all _ fun _ u => (e u).elim
  subst e
  dsimp only
  rw [hs, Option.elim_some, pub']
  refine (sure_valid ..).next ((sure_point _).next ((sure_hash _).next fun _ => ⟨⟨fine, safe⟩, ?_, fun u => u.2.elim (· excused) (·.2.2 rfl)⟩))
  rintro ⟨-, ⟨_, m, -, off⟩ | ⟨_, a, _, b, -, -, ne, -⟩⟩
  · cases List.mem_singleton.1 m; exact off inside
  · exact ne ((List.mem_singleton.1 a).trans (List.mem_singleton.1 b).symm)

/-! ## The claim -/
set_option exponentiation.threshold 1000 in
theorem excuses : Excuses := by
  obtain ⟨E, all, right, alike⟩ := Luck.Every.everyBlock
  refine ⟨E, right, fun F T N C t I msg few many most good any has => lt_of_le_of_ne ENNReal.toReal_nonneg fun zero => ?_⟩
  have one : 0 < T := by omega
  obtain ⟨prf, lucky⟩ := Luck.some_luck all right F.hash T N ∅ t I msg one many most (fun j m => ⟨good j m, notMem_empty j⟩) any has
  have room : T ≤ N := many.trans ((card_le_card_of_injOn (t := range N) (·.val) (fun j m => mem_coe.2 (mem_range.2 (good j m)))
    fun _ _ _ _ e => Fin.ext e).trans_eq (card_range N))
  let bad (κ : Graupel.Keys) : Prop := ¬ Proof.Two.Up.Setup.Exact (setup E T N ∅) κ.below
  have never (g₀ : (z : Oracle) → z.Ans) : Sure g₀ (Live.opening (Adaptive.Control.keyed F prf) T N ∅ t I msg) fun y =>
      (∃ a, Lucky (Adaptive.Control.keyed F prf) g₀ y.1 t y.2.1 y.2.2 a) → bad y.1 := by
    let g : (z : Query) → z.Ans := fun | .inl z => g₀ z | .inr (k, x) => prf k x
    have full (z : Query) : g z ∈ z.law.support := by
      rcases z with z | ⟨_, ⟨_, _, _ | _ | _ | _, _⟩ | _ | ⟨_, _, _ | _ | _ | _ | _ | _ | _ | _, _⟩⟩ <;>
        first | exact law_full g₀ z | exact PMF.mem_support_uniformOfFintype _
    have lost := (sure_via (g := g₀) fun _ _ _ _ => .rfl).1 (sure_bind.1 (sure_bind.1 (sure_of_zero _ full ((success_run ..).symm.trans zero.symm))))
    refine ((sure_bind.1 lost).and sure_key).bind fun κ ⟨u, key⟩ a ma K mK => sure_map.2 ?_
    replace u := sure_pure.1 (u a ma K mK)
    let D := dealtBy (Adaptive.Control.keyed F prf) T N κ a K
    have start : below g (begun F T N (D.table, D.state E T N), []) = (D.start _ ∅, []) := congrArg (·, []) (down_start D)
    have signed := sure_signed (g := g₀) (F := Adaptive.Control.keyed F prf) (msg := msg) one many good any has most alike key a K
    erw [← start] at signed
    simp only [Adaptive.Control.lifted, Hop.via_bind, LawfulMonad.bind_assoc] at u
    replace u := sure_serve_bind.1 u
    erw [← show _ = Prog.via _ _ from relay_first (prf := prf) _] at u
    have back := (relay_iff (g := g) _ _ fun y => (∃ a, Lucky (Adaptive.Control.keyed F prf) g₀ κ t y.1 y.2.1 a) → bad κ).2
      (((u.and ((relay_iff (g := g) ..).1 signed)).and (Traced.serve _ _ (traced_start D))).mono ?_)
    · erw [start] at back
      exact (congrArg (Sure g₀ · _) (Trace.onto (H := (Graupel.model _ T N).answer) Prod.fst
        (fun _ _ => (Proof.Text.map_twice ..).trans (id_map _)) _ (D.start _ ∅, []))).mp (sure_map.2 back)
    rintro ⟨r, s⟩ ⟨⟨u, signed⟩, whole⟩ luck exact
    replace u := sure_serve_bind.1 u
    erw [← show _ = Prog.via _ _ from relay_last (prf := prf) _ _] at u
    obtain ⟨⟨σ, c, l⟩, ⟨⟨u, h⟩, whole⟩, -⟩ :=
      ((u.and ((relay_iff (g := g) ..).1 (signed luck exact))).and (Traced.serve _ _ whole)).may.exists
    obtain ⟨_, ⟨u, h⟩, -⟩ := ((sure_serve_bind.1 u).and (excused_after few many good whole h)).may.exists
    obtain ⟨_, ⟨u, h⟩, -⟩ := (Sure.and h (P' := Not) u).may.exists
    exact h u
  have a : luck (Adaptive.Control.keyed F prf) T N ∅ t I msg ≤ (Env.random Oracle.dist).Pr (keyGen >>= fun κ => pure (bad κ)) := by
    rw [luck_eq]
    refine (Trace.goal_le (f' := fun y => pure (bad y.1)) fun g => (never g).mono fun y u => (Classical.em (bad y.1)).symm.imp
      (fun e => (sure_some ..).mono fun _ v w => e (u (v.1 w))) id).trans ?_
    rw [Live.opening, LawfulMonad.bind_assoc]
    exact Trace.goal_le fun g => sure_all _ fun κ => (Classical.em (bad κ)).symm.imp
      (fun e => sure_bind.2 fun _ _ _ _ => sure_map.2 (sure_all _ fun _ => e)) id
  have b : (Env.random Oracle.dist).Pr (keyGen >>= fun κ => pure (bad κ)) ≤ 2 ^ (-990 : ℝ) + 2 ^ (-193 : ℝ) := by
    rw [Env.Pr, Out.law_random, bind_pure_comp, lazy_map]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) (inexact_le room most one (by positivity) right)
  have small {e : ℝ} (h : e ≤ -40) : (2 : ℝ) ^ e ≤ 1 / 2 ^ 40 := (Real.rpow_le_rpow_of_exponent_le one_le_two h).trans_eq (by
    rw [Real.rpow_neg zero_le_two, one_div]; norm_num)
  have c := small (e := -990) (by norm_num); have d := small (e := -193) (by norm_num)
  have e := lucky.trans (a.trans (b.trans (add_le_add c d)))
  norm_num at e
end Graupel.Adaptive.Strong.Control
