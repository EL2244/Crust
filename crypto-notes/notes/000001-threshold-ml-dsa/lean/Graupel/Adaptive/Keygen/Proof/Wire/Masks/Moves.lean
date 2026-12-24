import Graupel.Adaptive.Keygen.Proof.Wire.Masks.Stop
/-! # The layer hides the secrets of h: reads, moves of signing, falls and the end of the engine -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Wire.Hide
open Classical Finset Function Common Common.Threshold
open Graupel.Keygen.Whole (Names Held Point View honest handed follows)
open Graupel.Keygen.Whole.Mirror (map_same bind_same)
open Graupel.Keygen.Whole.Bridge (alone put_other)
open Graupel.Keygen.Links (Tools Seat Order Peer)
open Graupel.Keygen.Links.Trim (Near Calm step_near step_cut leaves_seq leaves_all)
open Graupel.Release (Entry)
open _root_.Graupel.Adaptive.Keygen.One (mem_fallen fallen_corrupt signing_corrupt signing_oracle leaves_onQuery)
variable {Λ : Tools} {T N : ℕ} {h : Party} {loads : Table → Prop} {E : Evaluator} {F : Primitives E} {c : Count} {e : Spare} {P : Stand}

/-! ## Reads -/
/-- Both games run one program that writes nothing, and they keep their states. -/
theorem same_read {α β : Type} {p : Base Λ α} (hp : Calm Reads p) {f : α → β × Mid Λ T N F} {f' : α → (β × Desk Λ) × Lone T N F} {a k b}
    {t : Answers × Notes Λ} (o : Tied T N h F P a k b t.2) (e : ∀ r, (f r).1 = (f' r).1.1 ∧ (f r).2 = a ∧ (f' r).1.2 = k ∧ (f' r).2 = b) :
    Coupled (Alike T N h F P) 1 0 (lawWith tables (f <$> p) t) (lawWith tables (f' <$> p) t) := by
  rw [lawWith_map, lawWith_map]
  refine map_same _ fun r hr => ⟨(e _).1, rfl, ?_⟩
  dsimp only
  rw [(e _).2.1, (e _).2.2.1, (e _).2.2.2]
  exact o.holds (holds_law hp t r hr).2
theorem onOver_call (z : Ask) : onOver Λ (call z) = call (R := Two Ask.Ans (Note.Ans Λ)) (.inl z) := via_call ..
theorem reads_ask (z : Ask) : Calm Reads (call (R := Two Ask.Ans (Note.Ans Λ)) (.inl z)) := ⟨trivial, fun _ => trivial⟩
theorem law_map {α β : Type} (f : α → β) (p : Keygen.Code α) (t : Answers × Notes Λ) :
    lawWith tables (f <$> onOver Λ p) t = (lawWith (ro dist) p t.1).map fun r => (f r.1, r.2, t.2) := by
  rw [lawWith_map, law_onOver, PMF.map_comp]; rfl
theorem onQuery_map {α β : Type} (f : α → β) (p : Prog Query Query.Ans α) : onQuery (f <$> p) = f <$> onQuery p := via_map ..
theorem keeps_stream (z) : Keeps T N h loads F c e P (fun _ _ => True) (.inl (.stream z) : Call Λ T N F ⊕ Names) := by
  rintro whole a k ⟨n, K, s, g', l'⟩ t o -
  rw [serving, middle, serve_map, serve_solo, Solo.answer, onOver_map, onOver_call, Functor.map_map, Functor.map_map]
  exact same_read (reads_ask (.inr z)) o fun _ => ⟨rfl, rfl, rfl, rfl⟩
theorem keeps_hash (z) : Keeps T N h loads F c e P (fun _ _ => True) (.inl (.hash z) : Call Λ T N F ⊕ Names) := by
  rintro whole a k b t o -
  rw [serving, middle, serve_map, serve_note, Functor.map_map]
  exact same_read (p := note (.read (.inl z))) (Near.call trivial) o fun _ => ⟨rfl, rfl, rfl, rfl⟩
theorem keeps_look (z) : Keeps T N h loads F c e P (fun _ _ => True) (.inl (.look z) : Call Λ T N F ⊕ Names) := by
  rintro whole ⟨k, u⟩ _ b t o -
  obtain ⟨x, y, L, rfl, -⟩ := o.cover
  rw [serving, middle, serve_ite]
  by_cases s : Shown k.fallen z
  · rw [if_pos s, if_pos (show Shown (veiled h k x y L).fallen z from s), serve_map, serve_note, Functor.map_map]
    exact same_read (p := note (.read (.inr z))) (Near.call trivial) o fun _ => ⟨rfl, rfl, rfl, rfl⟩
  · rw [if_neg s, if_neg (show ¬ Shown (veiled h k x y L).fallen z from s)]
    exact Coupled.pure ⟨rfl, rfl, o⟩

/-! ## A step of signing -/
section
variable {i : Party} {u : State E × List (State E)} (inside : Keygen.Links.Trim.Inside N i u.1) (lt : i.val < N) (run x) (w : Log (scheme F T N))
include inside lt
theorem alone_trim : alone (model F T N) i run x w (trimmed N u) () =
    Option.map (fun y => ((y.1.1, trimmed N y.1.2), y.2)) <$> alone (model F T N) i run x w u () := by
  have step (a) : (scheme F T N).step i run x a (trimmed N u) = (fun y => (y.1, trimmed N y.2)) <$> (scheme F T N).step i run x a u := by
    refine (congrArg Threshold.onOracles ?_).trans (via_map ..)
    rw [show input (trimmed N u).1.secrets x = input u.1.secrets x from rfl]
    cases input u.1.secrets x with
    | none => rfl
    | some x =>
      have e := (step_near inside lt run x).via (h := answers F (trimmed N u).1.secrets.keys) (h' := answers F u.1.secrets.keys) fun
        | .oracle _, _ | .hash _, _ => rfl
        | .prf j y, l => congrArg (fun k => answers F (fun _ => k) (.prf j y)) (if_pos l)
      have cut : step (trimmed N u).1 run x = (fun y => (y.1, trim N y.2)) <$> step u.1 run x := step_cut N u.1 run x
      simp only [Option.elim, cut, via_map, e]
      exact (Functor.map_map ..).trans (Keygen.Links.Trim.map_map fun _ => rfl)
  unfold alone
  split_ifs
  · rw [_root_.map_bind]
    refine congrArg _ (funext fun a => ?_)
    rw [step]
    erw [serve_map]
    exact (Functor.map_map ..).trans (Keygen.Links.Trim.map_map fun _ => rfl)
  · rfl
theorem alone_inside : Leaves (fun o => ∀ y ∈ o, Keygen.Links.Trim.Inside N i (y.1.2 : State E × List (State E)).1) (alone (model F T N) i run x w u ()) := by
  unfold alone
  split_ifs
  swap
  · exact nofun
  refine leaves_seq (leaves_all _) fun a _ => leaves_map (Plays.leaves_serve (P := fun y => Keygen.Links.Trim.Inside N i y.2.1) _ ?_ ())
    fun y e _ m => Option.some.inj m ▸ e
  refine Plays.leaves_via _ ?_
  cases input u.1.secrets x with
  | none => exact inside
  | some x => exact leaves_map (Plays.leaves_via _ (step_near inside lt run x).leaves) fun _ e => e
end
theorem entries_trim (κ) {g g' : Config (scheme F T N)} {i : Party} (e : g.state i = trimmed N (g'.state i)) (run x r) :
    After.entries F T N Tamper.Release.Answered κ g' (.step i run x) r = After.entries F T N Tamper.Release.Answered κ g (.step i run x) r := by
  rcases x with x | x
  · rfl
  rcases r with _ | ⟨o, _⟩
  · cases x <;> rfl
  cases x <;> cases o <;> first | rfl | (simp only [After.entries, e]; rfl)
theorem Games.fallen {k : Desk Λ} {n g g'} (o : Games T N F P k n g g') : fallen T N F g' = fallen T N F g := by unfold Keygen.fallen; rw [o.log]
theorem keeps_move (x) : Keeps T N h loads F c e P (fun _ _ => True) (.inl (.move x) : Call Λ T N F ⊕ Names) := by
  rintro whole ⟨k, g, l⟩ _ ⟨n, K, z, g', l'⟩ t o -
  obtain ⟨a, y, L, rfl, -⟩ := o.cover
  obtain rfl : l' = l := o.record
  have op : Open Λ T N F (veiled h k a y L).seats x ↔ Open Λ T N F k.seats x := by
    cases x <;> simp only [Open, veiled_seats, veil_round]
  rw [serving, middle, serve_map, serve_ite, op]
  split_ifs with op
  swap
  · exact Coupled.pure ⟨rfl, rfl, o⟩
  rw [serve_move]
  rcases x with q | ⟨i, r, x⟩ | i | ⟨_, x⟩
  · rw [if_pos (show z.Open T N h F (.oracle q) from trivial), signing_oracle, signing_oracle, onOver_map, onOver_map, onOver_call,
      Functor.map_map, Functor.map_map, Functor.map_map]
    exact same_read (reads_ask (.inl q)) o fun _ => ⟨rfl, rfl, rfl, rfl⟩
  · obtain ⟨lt, st⟩ := o.order.stored i op
    rw [if_pos (show z.Open T N h F (.step i r x) from o.sync.changed.trans st)]
    by_cases f : i ∈ fallen T N F g
    · rw [Plays.signing_fallen f, Plays.signing_fallen (o.games.fallen ▸ f)]
      exact Coupled.pure ⟨rfl, rfl, o⟩
    obtain ⟨d, st⟩ := Option.isSome_iff_exists.1 st
    obtain ⟨v, pub, all⟩ := o.games.after d st
    have hi : i ∈ honest N k.fallen := mem_honest.2 ⟨lt, o.fallen ▸ f⟩
    obtain ⟨-, inside, -, -, -, same⟩ := all i hi
    replace same : g.state i = trimmed N (g'.state i) := (if_pos op).mp same
    have log : g'.log = g.log := o.games.log
    rw [Plays.signing_step, Plays.signing_step, same, alone_trim inside lt, log]
    erw [onQuery_map, Functor.map_map]
    rw [onOver_map, onOver_map, Functor.map_map, Functor.map_map, Functor.map_map, law_map, law_map]
    refine map_same _ fun u hu => ⟨?_, rfl, ?_⟩
    · dsimp only; rcases u.1 with _ | _ <;> rfl
    have sec := lawWith_leaves (leaves_onQuery (Plays.step_secrets i r x g.log (g'.state i) ())) t.1 u hu
    have ins := lawWith_leaves (leaves_onQuery (alone_inside inside lt r x g.log)) t.1 u hu
    dsimp only
    refine ⟨o.safe, o.fallen.trans (Plays.fallen_put ..).symm, o.named, o.keys, ?_, o.order, o.cover, o.sync, ?_, fun j hj => ?_,
      fun m => by simp [show k.handle = none from m] at st, fun d' m => ⟨v, ?_, fun j hj => ?_⟩⟩
    · refine congrArg (· ++ l') ((entries_trim _ same ..).trans ?_)
      rcases u.1 with _ | _ <;> rfl
    · rcases u.1 with _ | u
      exacts [log, congrArg (Log.add · _) log]
    · exact (put_other _ _ _ _ _ (by rintro rfl; exact hj op)).trans (o.games.idle j hj)
    · rcases u.1 with _ | u <;> exact pub
    · obtain rfl : d = d' := Option.some.inj (st.symm.trans m)
      by_cases q : j = i
      · subst q
        rcases hu' : u.1 with _ | w
        · exact all j hj
        · obtain ⟨a1, -, a3, a4, a5, -⟩ := all j hj
          have s := sec w hu'
          dsimp only
          rw [Keygen.Whole.Bridge.put_self, s]
          exact ⟨a1, ins w hu', a3, a4, a5, (if_pos op).mpr (Keygen.Whole.Bridge.put_self ..)⟩
      · dsimp only
        rw [put_other i r x g' _ q]
        erw [put_other i r x g _ q]
        exact all j hj
  · exact op.elim
  · exact x.elim

/-! ## Parties take their rows -/
section
variable {k : Desk Λ} {g g' : Config (scheme F T N)} {l l' : List Entry} {x y : Party → Point} {L} {n m : Bool} {K} {z : Solo} {t : Notes Λ}
/-- The parties of S, which wait in round 21, take the rows u. -/
def entered (k : Desk Λ) (m : Bool) (S : Party → Prop) (u : Party → Held) : Desk Λ :=
  { k with named := m, seats := fun j => if S j then { k.seats j with held := u j, round := 22 } else k.seats j }
theorem tied_enter (fit : Plays.Fit T N h) (o : Tied T N h F P (k, g, l) (veiled h k x y L) (n, K, z, g', l') t) (pts : Points N h P k z x L)
    (S : Party → Prop) (u : Party → Held) (waits : ∀ j, S j → (k.seats j).round = 21) (honest' : ∀ j, S j → j ∈ honest N k.fallen ∨ S h)
    (hm : if S h then k.named = false ∧ m = true else m = k.named) :
    Tied T N h F P (entered k m S u, g, l) (veiled h (entered k m S u) x y L)
      (m, K, if S h then { z with held := u h, round := 22 } else z, g', l') t := by
  have s := o.sync; have w := o.order; have G := o.games
  dsimp only at s w G
  have onto {j} (a : S j) : (entered k m S u).seats j = { k.seats j with held := u j, round := 22 } := if_pos a
  have off {j} (a : ¬ S j) : (entered k m S u).seats j = k.seats j := if_neg a
  have field {β : Type} (f : Seat Λ → β) (e : ∀ a v, f { a with held := v, round := 22 } = f a) (j) :
      f ((entered k m S u).seats j) = f (k.seats j) := by
    by_cases a : S j
    · rw [onto a, e]
    · rw [off a]
  have late {j} (a : 23 ≤ ((entered k m S u).seats j).round) : ¬ S j := fun b => by rw [onto b] at a; simp at a
  have none {j} (a : S j) (ι) : k.said j ι = none := Option.eq_none_iff_forall_ne_some.2 fun v e => by
    have := w.range j ι v e; have := waits j a; omega
  have free {j} (a : S j) : k.handle = Option.none := by
    rcases honest' j a with b | b
    · exact not_stored w G b (by rw [waits j a]; omega) (by rw [waits j a]; omega)
    · exact not_stored w G (o.lead fit) (by rw [waits h b]; omega) (by rw [waits h b]; omega)
  have fixed : let z' : Solo := if S h then { z with held := u h, round := 22 } else z
      z'.given = z.given ∧ z'.draw = z.draw ∧ z'.lift = z.lift ∧ z'.sent = z.sent ∧ z'.changed = z.changed := by
    dsimp only; split_ifs <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨f1, f2, f3, f4, f5⟩ := fixed
  have unnamed (q : m = false) : ¬ S h ∧ k.named = false := by
    by_cases a : S h
    · rw [if_pos a] at hm; rw [hm.2] at q; cases q
    · rw [if_neg a] at hm; exact ⟨a, hm ▸ q⟩
  refine ⟨o.safe, o.fallen, rfl, o.keys, o.record, ⟨fun j => (field (·.me) (fun _ _ => rfl) j).trans (w.me j),
      fun q => by rw [off (unnamed q).1]; exact w.waits (unnamed q).2, fun j ι v e => ?_, fun j a b => ?_, fun j e => ?_, fun j hj e => ?_,
      w.dealt, w.out, w.later⟩,
    ⟨x, y, L, rfl, fun j a b => ?_, pts.late, fun j v e => ?_, fun j a b => (field (·.points) (fun _ _ => rfl) j).trans (pts.other j a b),
      fun a b => ?_, fun a => f1.trans (pts.before a), fun a j b => (pts.after a j b).trans (congrFun f1 j).symm⟩,
    ⟨f2.trans s.draw, ?_, f3.trans s.lift, fun q => by rw [off (unnamed q).1, f4]; exact s.fresh (unnamed q).2, f5.trans s.changed, fun e => ?_, fun e => ?_,
      fun a b => ?_, fun a b => ?_, fun v e => (congrFun f4 28).trans (s.list v e), fun v e => ?_⟩,
    G.log, fun j e => G.idle j ?_, G.before, fun d e => ?_⟩
  · rw [off fun a => nomatch (none a ι).symm.trans e]; exact w.range j ι v e
  · have q := late a; rw [off q] at a b ⊢; exact w.now j a b
  · have q := late (j := j) (e.ge.trans' (by omega)); rw [off q] at e; exact w.stored j e
  · have q := late (j := j) (e.ge.trans' (by omega)); rw [field (·.vow) (fun _ _ => rfl) h]; rw [off q] at e ⊢; exact w.listed j hj e
  · by_cases q : S j
    · exact pts.early j (by rw [waits j q]; omega) (by rw [waits j q]; omega)
    · rw [off q] at a b; exact pts.early j a b
  · have q : ¬ S j := fun q => by rw [pts.early j (by rw [waits j q]; omega) (by rw [waits j q]; omega)] at e; cases e
    rw [off q, f1]; exact pts.got j v e
  · have q := late (j := h) (b.trans' (by omega)); rw [off q] at b ⊢; rw [f1]; exact pts.own a b
  · by_cases q : S h
    · rw [onto q, if_pos q]
    · rw [off q, if_neg q]; exact s.held
  · have q := late e.ge; rw [off q] at e ⊢; exact s.masks e
  · have q := late (j := h) (e.trans' (by omega)); rw [off q] at e ⊢; exact s.errors e
  · by_cases q : S h
    · rw [onto q, if_pos q]
    · rw [off q] at a b ⊢; rw [if_neg q]; exact s.round a b
  · by_cases q : S h
    · rw [if_pos q] at hm
      rw [onto q, if_pos q]
      show ((z.sent 22).getD .start) = (k.seats h).view
      rw [(s.fresh hm.1).1, (s.fresh hm.1).2]; rfl
    · rw [off q] at a b ⊢; rw [if_neg q]; exact s.view a b
  · have q : ¬ S h := fun a => nomatch (none a 31).symm.trans e
    rw [off q, if_neg q]; exact s.last v e
  · by_cases q : S j
    · rw [waits j q]; omega
    · rwa [off q] at e
  · have : entered k m S u = { k with named := m } :=
      congrArg (fun s => ({ k with named := m, seats := s } : Desk Λ)) (funext fun j => if_neg fun a => nomatch (free a).symm.trans e)
    rw [this]; exact G.after d e
theorem entered_one (j u) : entered k m (· = j) (fun _ => u) =
    { k with named := m, seats := update k.seats j { k.seats j with held := u, round := 22 } } :=
  congrArg (fun s => ({ k with named := m, seats := s } : Desk Λ)) (funext fun i => by
    by_cases q : i = j
    · subst q; rw [update_self, if_pos rfl]
    · rw [update_of_ne q, if_neg q])
theorem veiled_one (j u) : veiled h { k with named := m, seats := update k.seats j { k.seats j with held := u, round := 22 } } x y L =
    { veiled h k x y L with named := m, seats := update (veiled h k x y L).seats j { (veiled h k x y L).seats j with
      held := if j = h then 0 else u, round := 22 } } :=
  congrArg (fun s => ({ veiled h k x y L with named := m, seats := s } : Desk Λ)) (funext fun i => by
    by_cases q : i = j
    · subst q; simp only [update_self, veiled_seats, veil]; split_ifs <;> rfl
    · simp only [update_of_ne q, veiled_seats])
end
theorem keeps_seat (fit : Plays.Fit T N h) (j u) : Keeps T N h loads F c e P (fun _ _ => True) (.inl (.seat j u) : Call Λ T N F ⊕ Names) := by
  rintro whole ⟨k, g, l⟩ _ ⟨n, K, z, g', l'⟩ t o -
  obtain ⟨x, y, L, rfl, pts⟩ := o.cover
  obtain rfl : n = k.named := o.named
  refine Coupled.pure ⟨rfl, rfl, ?_⟩
  by_cases a : ¬ whole ∧ j ∈ honest N k.fallen ∧ j ≠ h ∧ (k.seats j).round = 21
  swap
  · rw [seated, seated, if_neg a, if_neg (by rwa [veiled_seats, veil_round])]; exact o
  have ne : ¬ h = j := fun q => a.2.2.1 q.symm
  have := tied_enter (m := k.named) fit o pts (· = j) (fun _ => u) (by rintro _ rfl; exact a.2.2.2) (by rintro _ rfl; exact .inl a.2.1) (if_neg ne ▸ rfl)
  rw [if_neg ne, entered_one, veiled_one, if_neg a.2.2.1] at this
  rw [seated, seated, if_pos a, if_pos (by rwa [veiled_seats, veil_round])]
  exact this
theorem keeps_names (fit : Plays.Fit T N h) (σ) : Keeps T N h loads F c e P (fun whole k => whole → k.named = false → ∀ j, (k.seats j).round = 21)
    (.inr σ : Call Λ T N F ⊕ Names) := by
  rintro whole ⟨k, g, l⟩ _ ⟨n, K, z, g', l'⟩ t o waits
  obtain ⟨a, y, L, rfl, pts⟩ := o.cover
  obtain rfl : n = k.named := o.named
  rw [serving, middle, serve_ite]
  rcases q : k.named with _ | _
  swap
  · rw [if_pos rfl, if_pos (show (veiled h k a y L).named = true from q)]
    exact Coupled.pure ⟨rfl, rfl, q ▸ o⟩
  rw [if_neg nofun, if_neg (show ¬ (veiled h k a y L).named = true from fun s => nomatch q.symm.trans s)]
  cases whole
  · refine bind_same _ fun d _ => Coupled.pure ⟨rfl, rfl, ?_⟩
    have := tied_enter (m := true) fit o pts (· = h) (fun _ => handed N (others N h) σ d.whole h) (by rintro _ rfl; exact o.order.waits q)
      (fun _ _ => .inr rfl) (if_pos rfl ▸ ⟨q, rfl⟩)
    rw [if_pos rfl, entered_one, veiled_one, if_pos rfl] at this
    exact this
  intro G G' h1 le
  have e := fun d : Keygen.Whole.Drawn => Plays.remainder (o.lead fit) σ d.whole
  refine (mean_bind ..).le.trans (le_trans (mean_mono _ fun d _ => (mean_bind ..).le.trans (e d _ (fun u' => G'
    ((((), { veiled h k a y L with named := true, seats := fun j => { (veiled h k a y L).seats j with
        held := if j = h then 0 else mixed k.fallen σ u' (some j), round := 22 } }),
      true, K, { z with held := handed N (others N h) (mixed k.fallen σ u') d.whole h, round := 22 }, g', l'), t))
    (fun _ => mean_le_one _ h1) fun u u' m => (mean_pure ..).le.trans (le _ _ ⟨rfl, rfl, ?_⟩))) ?_)
  · have := tied_enter (m := true) fit o pts (fun _ => True) (handed N k.fallen (mixed k.fallen σ u) d.whole) (fun j _ => waits rfl q j)
      (fun _ _ => .inr trivial) (if_pos trivial ▸ ⟨q, rfl⟩)
    have e₁ (u) : entered k true (fun _ => True) u = { k with named := true, seats := fun j => { k.seats j with held := u j, round := 22 } } := by
      simp only [entered, if_true]
    have e₂ : veiled h (entered k true (fun _ => True) (handed N k.fallen (mixed k.fallen σ u) d.whole)) a y L = { veiled h k a y L with
        named := true, seats := fun j => { (veiled h k a y L).seats j with
          held := if j = h then 0 else mixed k.fallen σ u' (some j), round := 22 } } := by
      refine congrArg (fun s => ({ veiled h k a y L with named := true, seats := s } : Desk Λ)) (funext fun j => ?_)
      have := congrFun m.1 j
      simp only [veiled_seats, veil, update_apply, entered, if_true] at this ⊢
      split_ifs at this ⊢ <;> simp only [this]
    rw [if_pos trivial, ← m.2, e₂, e₁] at this
    exact this
  · simp only [one_mul, add_zero]
    refine (mean_comm ..).le.trans (le_of_eq (Eq.symm ((mean_bind ..).trans (congrArg _ (funext fun u' => ?_)))))
    exact (mean_bind ..).trans (congrArg _ (funext fun d => mean_pure ..))
end Graupel.Adaptive.Keygen.Wire.Hide
