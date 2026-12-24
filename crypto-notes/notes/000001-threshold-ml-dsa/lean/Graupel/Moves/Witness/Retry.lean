import Graupel.Moves.Witness.Controls
import Graupel.Moves.Witness.Needs
/-! # An abandoned run: the move that follows it, and a committee whose shares come from another run -/
noncomputable section
namespace Graupel.Reshare.Moves.Control
open Classical Finset Function Common Common.Threshold
open Graupel.Control (Sure sure_bind sure_leaves)
open Graupel.Adaptive.After.Control (passes Keyed)
open Graupel.Luck.Tie (Only)
open Graupel.Reshare.AfterKeygen (title)
open Graupel.Reshare.Control (In Matched sure_rings seat_old old_iff stepAt prepareAt requestedAt)
variable {E : Evaluator} {L : Line} {kem : Kem} {F : Prims E L kem.CT} {α : Type} {g : (z : Query kem.CT) → z.Ans} {w : Conf F}
  {y : Given L kem} {C D A : Finset (Seat L)} {n : ℕ} {z : Taken E L kem} {key : RQ} {V : L.Place → Prop} {c : L.Place} {name : Digest}
attribute [local irreducible] rings Tamper.Short Verdict chance varied ends passes

/-- After an abandoned run the old committee holds its sharing as before, and the target is a committee of the key. -/
theorem plays_begun (h : Between y C D A n key V c name w z) (sized : Sized L) (short : Opening y.1 key) {l : Leg L} (path : Path C c [l])
    (small : n ≤ 2 ^ 21) (sub : D ∪ univ.sup l.falls ⊆ A) (few : #{j | (c, j) ∈ A} < L.t c) : Plays g (begun F true y c name l z) w fun r =>
      ∃ D' ⊆ D ∪ univ.sup l.falls, Stand y C D' (n + 768) (fun i n x => Told y V c i n x ∨ n = L.last + 4 ∧ x = asked y.1.pk ⟨c, name, l.signers, l.new⟩)
        r.2 r.1 ∧ Holder y C key c name (now r.1 r.2) ∧ Covered r.2.log l.new ∧ Grows w r.2 := by
  obtain ⟨ok, most, old, new, -⟩ := path
  have ready u := h.holder.ready (F := under F g) (u := u) (run := L.last + 4) sized short ok most old new
  refine plays_rounds (k := fun _ r => pure r.2) h.stand small (ready 0).1 (ready 0).2
    (by rintro _ _ ⟨q, -, e, -⟩; have := q.new.2; unfold runTo at e; omega) ?_
  intro _ r w' u s st grow _ e
  have less : D ∪ l.falls 0 ∪ l.falls 1 ∪ l.falls 2 ⊆ D ∪ univ.sup l.falls := by
    simp only [union_subset_iff, subset_union_left, true_and]
    exact ⟨⟨_root_.le_sup_of_le_right (le_sup (mem_univ _)), _root_.le_sup_of_le_right (le_sup (mem_univ _))⟩, _root_.le_sup_of_le_right (le_sup (mem_univ _))⟩
  have same (i) : (now r.2 w' i).1.seat = (s.m i).1.seat ∧ (now r.2 w' i).1.table = (s.m i).1.table ∧
      (now r.2 w' i).1.held = (s.m i).1.held ∧ (now r.2 w' i).2.dk = (s.m i).2.dk ∧ (now r.2 w' i).2.held = (s.m i).2.held := by
    by_cases v : ∃ b, In s.q b ∧ i = s.q.seat b
    swap; · exact e.rest i (fun b x a => v ⟨b, x, a⟩) ▸ ⟨rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨b, v, rfl⟩ := v
    rcases v with v | v
    · obtain ⟨ρ, a, k⟩ := (e.old b v).2.1; exact a ▸ ⟨rfl, rfl, rfl, k.1.1, k.1.2.2⟩
    · obtain ⟨ρ, a, k⟩ := e.new b v; exact a ▸ ⟨rfl, rfl, rfl, k.1.1, k.1.2.2⟩
  obtain ⟨f, low, zero, held⟩ := h.holder.shares
  refine ⟨_, less, st.more le_rfl fun _ _ _ => .imp_right (·.2), ⟨fun i o => ?_, ⟨f, low, zero, fun i v o => (same _).2.2.1.trans (held i v o)⟩,
    fun i j v v' o o' ne => by rw [(same _).2.2.2.2, (same _).2.2.2.2]; exact h.holder.pairs i j v v' o o' ne,
    fun i o lt => (same i).2.2.1.trans (h.holder.later i o lt)⟩, ?_, grow⟩
  · obtain ⟨a, b, -, d, -⟩ := same i
    exact ⟨a.trans (h.holder.placed i o).1, b.trans (h.holder.placed i o).2.1, d ▸ (h.holder.placed i o).2.2⟩
  obtain ⟨j, m, good⟩ : ∃ j ∈ l.signers, (c, j) ∉ A := by
    by_contra! all
    exact (few.trans_le ok.2.1).not_ge (card_le_card fun j m => mem_filter.2 ⟨mem_univ _, all j m⟩)
  have began (j) (m : j ∈ s.q.signers) := e.began _ (.inl (old_iff.2 m))
  have dealt := (e.old _ (old_iff.2 m)).2.2
  simp only [seat_old] at began dealt
  obtain ⟨_, _, _, d⟩ := dealt fun v => good (sub (less v))
  have pub : w'.log.pub = s.y := st.pub
  refine .inr ⟨_, _, holds_mono grow.1 (h.holds j (ok.1 j m) good), ok.1 j m, ok.2.1.trans (card_le_card_of_injOn (Prod.mk c) (fun i v => mem_coe.2
    (mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, rfl, ok.1 i v⟩, ?_⟩)) fun _ _ _ _ x => congrArg (·.2) x), _, _, _, _,
      pub ▸ (began j m fun v => good (sub (less v))).1, d⟩
  by_cases o : (c, i) ∈ D ∪ l.falls 0 ∪ l.falls 1 ∪ l.falls 2
  exacts [.inr (honest_iff.not.2 (not_not.2 ((st.corrupt _).2 o))), .inl ⟨_, pub ▸ (began i v o).1⟩]
theorem retried : Retried := fun E L _ F _ c d _ x x' msg sized opened aligned miss path path' few => by
  intro p
  let A := fallen ∅ [x, x']
  have run {g k κ a w} (m : Matched k) (short : Short (d.moved κ)) (at' : Changed ∅ d k κ a w) : Plays g (p ((d.moved κ).table, k.1)) w fun u =>
      Fit u.2.log ∧ (∀ i n q, ¬ u.2.log.Started i n (.sign q)) ∧ ∀ l f, Keeps A x'.new u.1 ⟨true, true, d.moved κ, d.handle, u.2, l, f⟩ := by
    have key : Opening (d.moved κ).table (ringElement κ.ok) := opening_key E short
    have all : ∅ ∪ univ.sup x.falls ∪ univ.sup x'.falls = A := by simp [A, fallen]
    refine (plays_begun (at'.between (A := A) sized m aligned) sized key path (by omega) (all ▸ subset_union_left) (few 0 (.inl rfl))).bind
      fun r ⟨D, sub, st, held, _⟩ => ?_
    have sub : D ∪ univ.sup x'.falls ⊆ A := all ▸ union_subset_union_left sub
    have ready u := (held.ready (F := under F g) (u := u) (run := runTo x'.new) sized key path'.1 path'.2.1 path'.2.2.1 path'.2.2.2.1).1
    refine Plays.map (Sure.mono (plays_moving st (by omega) (ready 0) (fun _ _ => notMem_empty _) ?_) ?_)
    · rintro _ _ (⟨q, -, e, -, v⟩ | ⟨e, -⟩)
      exacts [path'.1.2.2.ne' ((Fin.ext (Nat.add_right_cancel e)).trans v), by have := x'.new.2; unfold runTo at e; omega]
    rintro ⟨⟨_, z⟩, w'⟩ ⟨st, -, u, -, e⟩
    obtain ⟨j, v, good⟩ : ∃ j ∈ x'.signers, (0, j) ∉ A := by
      by_contra! all
      exact ((few 0 (.inl rfl)).trans_le path'.1.2.1).not_ge (card_le_card fun j m => mem_filter.2 ⟨mem_univ _, all j m⟩)
    obtain ⟨covered, holds⟩ := e.holds (ready u) st v (fun m => good (sub m)) (.dealt j)
    have told (i n c) (s : w'.log.Started i n c) : ∃ q : Request L, c = asked (d.moved κ).table.pk q ∧ Visits [x, x'] q.new := by
      rcases st.started i n c s with (⟨q, a, -, -, v⟩ | ⟨-, rfl⟩) | ⟨-, -, rfl⟩
      exacts [⟨q, a, .inl v⟩, ⟨_, rfl, .inr ⟨x, .head _, rfl⟩⟩, ⟨_, rfl, .inr ⟨x', .tail _ (.head _), rfl⟩⟩]
    refine ⟨fun r v => (card_le_card fun i m => mem_filter.2 ⟨mem_univ _, sub ((st.corrupt _).1 (mem_filter.1 m).2)⟩).trans_lt (few r (visited
      (y := ((d.moved κ).table, k.1)) (c := Fin.last _) (.inl rfl) (fun i n _ _ _ s => let ⟨q, a, b⟩ := told _ _ _ s; ⟨i, _, q, a, rfl, Fin.le_last _, b⟩) v)),
      fun _ _ _ s => (nomatch (told _ _ _ s).choose_spec.1), fun _ _ => ⟨covered, fun i v o => holds i v fun m => o (sub m), fun P many inside =>
        ((e.holder (ready u) held.placed fun i o lt => held.later i o (path'.1.2.2.trans lt)).opens many fun i v => ⟨inside i v, notMem_empty _⟩).trans
          (held.opens path'.1.2.1 fun i v => ⟨path'.1.1 i v, notMem_empty _⟩)⟩⟩
  exact ⟨ends_sure ∅ c d _ (fun _ => sure_rings opened) _ fun _ _ _ _ _ m _ short at' => Sure.mono (run m short at') fun _ u => u.2.2,
    always_won (fun _ => sure_rings opened) miss fun _ _ _ _ _ m key short at' => (run m short at').bind fun _ u =>
      Sure.mono (plays_forger rfl ⟨_, key.opens⟩) fun _ ⟨_, e, v⟩ => ⟨e ▸ u.1, e ▸ fresh_of u.1 fun _ _ _ _ _ _ s => (u.2.1 _ _ _ s).elim, v⟩⟩

/-! ## The runs in which a key is noted -/
/-- The message of round 7 goes to this run alone, and each request in this run is from committee o. -/
def Parted (run : ℕ) (o : L.Place) : Move (scheme F) → Prop
  | .step _ n (.inr (.inr (.lists _))) => n = run
  | .step _ n (.inl (.reshare h ..)) => n = run → h.com = committee o
  | _ => True
/-- So a key is noted in this run alone. -/
def Noting (run : ℕ) (o : L.Place) (w : Conf F) : Prop := (∀ s n k, w.log.Noted s n (.key k) → n = run) ∧
  ∀ s h new aux, w.log.Started s run (.reshare h new aux) → h.com = committee o
theorem plays_parted {run o} {p : Player F α} (only : Only (Parted run o) p) (h : Noting run o w) : Plays g p w fun r => Noting run o r.2 := by
  induction p generalizing w with
  | ret a => exact h
  | draw q k ih => exact fun b _ => ih b (only b) h
  | ask x k ih =>
    refine sure_bind.2 (Sure.mono (P := fun r => Noting run o r.2) ?_ fun r => ih _ (only.2 _))
    rcases x with z | ⟨i, n, x⟩ | i | ⟨c, x⟩
    · exact h
    · by_cases ok : Steps F w.log i n x
      swap; · erw [Model.answer.eq_2, if_neg ok]; exact h
      refine (answer_step (Q := fun y => ∀ t, y.1 = .inr (.stored t) → ∃ l o d v z u, x = .inr (.inr (.lists l)) ∧
        (w.state i).1.1.runs n = .listed o d v z u) ok (sure_leaves (Proof.Text.leaves_serve
          (AfterKeygen.Control.stored_listed (knowing F _ (w.state i).1.1) n x) ..))).mono ?_
      rintro _ ⟨o, m, stored, rfl⟩
      refine ⟨fun s n' pk ⟨_, _, _, ev, note⟩ => (List.mem_cons.1 ev).elim (fun e => ?_) fun ev => h.1 s n' pk ⟨_, _, _, ev, note⟩,
        fun s _ _ _ u => (started_add u).elim (h.2 s _ _ _) fun ⟨_, a, b⟩ => by subst b; exact only.1 a.symm⟩
      cases e
      obtain ⟨t, rfl⟩ := Mirror.key_stored note
      obtain ⟨l, _, _, _, _, _, rfl, -⟩ := stored t rfl
      exact only.1
    · rw [answer_fall]
      split_ifs
      exacts [h, ⟨fun s n k ⟨_, _, _, m, v⟩ => h.1 s n k ⟨_, _, _, (List.mem_cons.1 m).resolve_left nofun, v⟩, fun s _ _ _ u => h.2 s _ _ _ (started_fall.1 u)⟩]
    · erw [Model.answer.eq_4]
      split_ifs <;> exact h
section
variable {run : ℕ} {o : L.Place}
theorem parted_takes (B z) : Only (Parted run o) (takes F B z) := by
  induction B generalizing z with
  | nil => trivial
  | cons s l ih => exact ⟨trivial, fun _ => ih _⟩
theorem parted_go {n q B l} {x : Number → Input' L kem} (h : ∀ k s, Parted (F := F) run o (.step s n (x k))) :
    Only (Parted run o) (takes F B z >>= round F y.2 q n x l) := by
  have ask {β : Type} (p : Prog (Query kem.CT) Query.Ans β) : Only (Parted run o) (asks F p) := by
    induction p with
    | ret => trivial
    | draw _ _ ih => exact ih
    | ask _ _ ih => exact ⟨trivial, ih⟩
  refine (parted_takes ..).bind fun z => ?_
  induction l generalizing z with
  | nil => trivial
  | cons k l ih =>
    refine Only.bind ?_ fun _ => (ih _).bind fun _ => trivial
    cases z (q.seat k)
    exacts [⟨h k _, fun _ => trivial⟩, (ask _).bind fun _ => trivial]
end
theorem parted_outside {o r P t I msg} : Only (Parted (runTo r) o) (outside F y o r P t I msg) := by
  have step {n} {x : Seat L → Input' L kem} (l) (h : ∀ s, Parted (F := F) (runTo r) o (.step s n (x s))) : Only (Parted (runTo r) o) (lifted F (stepAt (F := F) n x l)) := by
    induction l with
    | nil => trivial
    | cons s l ih =>
      simp only [lifted] at ih; simp only [stepAt, lifted, via_bind, via_pure]
      exact ⟨h s, fun _ => ih.bind fun _ => trivial⟩
  refine (parted_takes ..).bind fun _ => Only.bind ?_ fun _ => Only.bind ?_ fun _ =>
    ⟨trivial, fun _ => ⟨trivial, fun _ => ⟨trivial, fun _ => ⟨trivial, fun _ => trivial⟩⟩⟩⟩
  · unfold moving
    iterate 7 refine Only.bind (parted_go fun _ _ => by first | exact rfl | exact fun _ => rfl | trivial) fun _ => ?_
    trivial
  simp only [lifted] at step
  simp only [requestedAt, prepareAt, lifted, via_bind, via_map, via_pure]
  refine Only.bind ?_ fun _ => Only.bind (step _ fun _ => trivial) fun _ => trivial
  iterate 4 refine Only.bind (step _ fun _ => trivial) fun _ => ?_
  trivial
theorem unheld : Unheld := fun E L kem F _ c d o r P t I msg sized opened miss later ok most pass many inside any has _ P' aligned path => by
  have ne : L.last + 4 ≠ runTo r := by have := r.2; unfold runTo; omega
  have run {g k κ a w} (m : Matched k) (key : Keyed κ) (short : Short (d.moved κ)) (at' : Changed ∅ d k κ a w) : let y := ((d.moved κ).table, k.1)
      Plays g (begun F true y 0 (F.hash (title d.handle y.1)) ⟨P', r, fun _ => ∅⟩ (fun _ => none) >>= fun _ => outside F y o r P t I msg) w fun u =>
        u.1.1 = msg ∧ Verdict g κ.table.pk u.1 id ∧ Fit u.2.log ∧ Fresh u.2.log msg ∧ Covered u.2.log r ∧
        ∃ view, (model F).Trivial u.2.log (u.2.log.Released view) true (holding u.2.log r) msg 4 := by
    intro y
    have none {i n x o e} (v : .step i n x o e ∈ w.log.events) : False := absurd rfl (List.countP_eq_zero.1 (Nat.le_zero.1 at'.stand.short) _ v)
    refine Plays.bind (Sure.and (plays_begun (at'.between (A := ∅) sized m aligned) sized (opening_key E short :) path (by omega) (by simp)
      (by simpa using (sized 0).1)) (Sure.and (plays_sound at'.sound) (plays_parted (run := runTo r) (o := o) ?_
        ⟨fun _ _ _ ⟨_, _, _, v, _⟩ => (none v).elim, fun _ _ _ _ ⟨_, _, v⟩ => (none v).elim⟩))) ?_
    · unfold begun
      iterate 2 refine Only.bind (parted_go fun _ _ => by first | exact fun e => (ne e).elim | trivial) fun _ => ?_
      exact Only.bind (parted_go fun _ _ => trivial) fun _ => trivial
    rintro ⟨z, w₁⟩ ⟨⟨D, sub, st, held, covered, -⟩, sound, noting⟩
    obtain rfl : D = ∅ := subset_empty.1 (sub.trans (by simp))
    have now' (s) := st.now (notMem_empty s) (notMem_empty s)
    refine Sure.mono (Sure.and (plays_outside ⟨st.1, st.2, st.3, st.4, st.5, fun s _ => iff_of_false nofun (notMem_empty s)⟩ (by omega) sound
      (fun s => now' s ▸ held.placed s (notMem_empty s)) (fun s lt => now' s ▸ held.later s (notMem_empty s) lt) ?_ ⟨_, opening_key E short⟩
      ⟨_, key.opens⟩ sized later ok most pass many inside any has) (plays_parted parted_outside noting))
      fun x ⟨⟨a, v, sound, D, _, _, mem, grow, q⟩, noting⟩ => ⟨a, v, ?_⟩
    · rintro _ _ _ (u | ⟨rfl, rfl⟩)
      exacts [⟨told_late u, fun e => let ⟨_, _, b, _, v⟩ := u; path.1.2.2.ne' ((Fin.ext (Nat.add_right_cancel (e.symm.trans b))).trans v)⟩,
        ⟨⟨by omega, nofun⟩, ne⟩]
    have target {i n h new aux} (s : x.2.log.Started i n (.reshare h new aux)) : new = committee 0 ∨ new = committee r := by
      obtain ⟨_, _, (⟨_, e, -, -, v⟩ | ⟨-, e⟩) | e⟩ := q.moves _ _ _ _ _ s
      exacts [.inl (v ▸ (Command.reshare.inj e).2.1), .inr (Command.reshare.inj e).2.1, .inr (Command.reshare.inj e).2.1]
    have fit := fit_of (V := fun c => c = 0 ∨ c = r) q.corrupt (fun c u => u.elim .inl fun ⟨_, _, _, _, _, _, _, _, _, s, _⟩ =>
      (target s).imp committee_inj committee_inj) fun c e => (card_eq_zero.2 (filter_eq_empty_iff.2 fun j _ v => e.elim
        (fun e => later.ne (e.symm.trans (mem _ v))) fun e => ok.2.2.ne ((mem _ v).symm.trans e))).trans_lt (sized c).1
    have far {s} (u : Holds x.2.log s) : s.1 = 0 := by
      induction u with
      | dealt => rfl
      | moved _ began _ dealt asked _ noted ih =>
        obtain rfl := noting.1 _ _ _ noted
        obtain ⟨_, started, -, _, _, _, e, here⟩ := sound.log.deals _ _ _ _ _ _ dealt
        cases e
        cases sound.log.once _ _ _ _ began started
        exact (later.ne (ih.symm.trans (here.trans (committee_inj (noting.2 _ _ _ _ asked))))).elim
    obtain ⟨view, all⟩ := q.opened
    refine ⟨fit, fun did le c u ⟨_, _, enough, _⟩ => ?_, covered_mono (q.pub.trans st.pub.symm) (fun _ m => q.grows (grow m)) covered,
      view, q.trivial many inside all⟩
    obtain ⟨i, -, v, held⟩ := one_of (fit c u) enough
    obtain ⟨_, _, rfl, _, s, -⟩ := le _ _ v
    exact path.1.2.2.ne ((far held).symm.trans (q.signs _ _ _ s).2.1)
  refine ⟨Eq.trans (varied_sure ∅ c d (fun _ => sure_rings opened) _ miss False _ _ fun _ _ _ _ _ m key short at' => ?_) (if_neg id),
    always_won (fun _ => sure_rings opened) miss fun _ _ _ _ _ m key short at' => ?_⟩ <;> refine Sure.mono (run m key short at') ?_
  · rintro ⟨⟨_, _⟩, _⟩ ⟨rfl, -, -, -, covered, view, u⟩
    exact verdict_all fun _ => iff_false_intro fun v => v.2.2 view r covered u
  · rintro ⟨⟨_, _⟩, _⟩ ⟨rfl, a, b, u, -⟩
    exact ⟨b, u, a⟩
end Graupel.Reshare.Moves.Control
