import RobustTables.Witness.Chain.Played.Turns
import RobustTables.Witness.Run.Rounds
import RobustTables.Proof.Chain.Over.Own

/-! # An honest batch and its run for `u`: the rounds and the tally on own points -/
noncomputable section
namespace RobustTables.Chain.Witness.Played
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting MoulinTables MoulinTables.Wire
open MoulinTables.Run (Frame)
open RobustTools (Extra Wording Tallying Committing)
open RobustTools.Witness.Batch (Fn Sure host begin)
open Firm Firm.Course Batch
open RobustTables.Batch.Witness.Run (Choice Host Behind Goes Misses turns known)
open RobustTables.Witness.Run (collect message entered Served trueReply)
variable {p : Profile} {F : Frame p} {Y : Yard F} {C' : Sets p.Party p.f} {E : Extra (F.setting ∅ C')} {R : Y.firm.Course} [Fintype F.R.Slot] [Fintype F.R.R₁]
  {Q : Type} {A : Q → Type} {α β : Type}
open RobustTables.Witness (served_passes)
open RobustTables.Witness.Run (collect_congr takes_collect note_pass)
variable {X : Rules F ∅ C'} {N : ℕ} {late : Bool} {W : Ports E Q A} {code : F.Dg → Bytes} {key : Key} {υ : F.Dg → Finset p.Party → F.Rounds}
  {ω : Point E R} {h : Host E A} {ε : ℝ} {b : Name} {K : Finset Name} {k : R.Known} {o : R.Offer × R.Masks} {s₀ : Home Y} {G : R.Ground} {u : R.Sight}
  {w : Hall R × Under E R}

/-- What a step of `j` changes: its run, its seats in tallies, its stage and its points. -/
def own (b : Name) (w : Hall R × Under E R) (j : p.Party) : Option (R.Sight × Phase) × (R.Dg → Option (R.tallying ∅).commits.Seat) × Firm.Stage × Mine F :=
  (w.1.track.runs j b, fun κ => w.2.2.seat κ j, w.1.home.front.stage j b, w.1.home.mine j)
theorem own_put {s : Hall R} {e τ j u x l} (ne : l ≠ j) : own (E := E) b ({ s with track := s.track.put j b u x }, e, τ) l = own b (s, e, τ) l := by
  simp [own, Track.put, ne]
theorem own_seat {s : Hall R} {e τ κ j x l} (ne : l ≠ j) : own (E := E) b (s, e, Committing.State.put τ κ j x) l = own b (s, e, τ) l := by
  refine Prod.ext rfl (Prod.ext (funext fun κ' => ?_) rfl)
  by_cases c : κ' = κ
  · subst c; simp [own, Committing.State.put, ne]
  · simp [own, Committing.State.put, c]
variable (C' X key ω ε b K k o s₀ G) in
/-- The premises of the rounds: own points in the memory `s₀` give the messages and entries of the ground `G`. -/
structure Setup : Prop where
  (tied : Tied E R X ε) (sub : K ⊆ (Y.firm.attempts b).toFinset)
  has : ∀ j ∈ Y.crew b, j ∈ s₀.takers b ∧ Made s₀ j K
  forms : ∀ j ∈ Y.crew b, let G' := ground C' key k o (readPieces s₀ j (piecesOf C' (fun a => ω.o (.inr a)) s₀ b)) (readPoints s₀ j) j
    ∀ u : R.Sight, u.sending ∅ {j} G' b j = u.sending ∅ C'.1 G b j ∧ entering C' u G' b j = u.entering ∅ G b j C'
variable (b K k o s₀) in
/-- What all steps keep. -/
structure Kept (s : Hall R) : Prop where
  (known : s.track.known = some k) (offers : s.track.offers b = some o) (fixed : s.home.fixed = s₀.fixed) (has : s.home.has = s₀.has) (whole : ¬ s.split)
  one : ∀ K' ∈ s.home.front.chosen b, K' = K
  takers : s.home.takers = s₀.takers
theorem Kept.pieces {s : Hall R} (a : Kept b K k o s₀ s) (hid) : piecesOf C' hid s.home b = piecesOf C' hid s₀ b := by unfold piecesOf; rw [a.fixed]
theorem Kept.stands (S : Setup C' X key ω ε b K k o s₀ G) (a : Kept b K k o s₀ w.1) {j} (hj : j ∈ Y.crew b) (e : (own b w j).2.2 = (.ready, s₀.mine j)) :
    Stands C' key ω w.1 j b G :=
  ⟨k, o, a.known, a.offers, ⟨congrArg (·.1) e, a.takers ▸ (S.has j hj).1⟩, by
    unfold readPieces readPoints
    rw [a.pieces, a.has, show w.1.home.mine j = _ from congrArg (·.2) e]; exact S.forms j hj⟩
theorem Kept.put {s : Hall R} (a : Kept b K k o s₀ s) (j u x) : Kept b K k o s₀ { s with track := s.track.put j b u x } :=
  ⟨a.known, a.offers, a.fixed, a.has, a.whole, a.one, a.takers⟩
variable (C' ω b K s₀) in
/-- All preparers have passed on the view `u`. -/
def Through (u : R.Sight) (s : Hall R) : Prop := ¬ s.split ∧ s.home.front.chosen b = some K ∧ s.home.has = s₀.has ∧ ∀ j ∈ Y.crew b, s.home.front.stage j b = .passed ∧
  ∀ a ∈ Y.firm.attempts b, s.home.mine j (some (.attempt a)) =
    { s₀.mine j (some (.attempt a)) with second := fun c _ => lifted (piecesOf C' (fun a => ω.o (.inr a)) s₀ b a) (u.first.1 a) c j }

/-! ## The tally -/
theorem tally_ends (S : Setup C' X key ω ε b K k o s₀ G) (served : Served ∅ C' G b ω.w u) (len : u.said.length = Sight.rounds R b) (named : u.first.2 = K)
    {d : p.Party → Option R.Dg} (kept : Kept b K k o s₀ w.1) (sat : ∀ j ∈ Y.crew b, ∃ salt, d j = some (ω.hash (.commit u.last j (entered ∅ C' G b ω.t u j) salt)) ∧
      own b w j = (some (u, .committed), update (fun _ => none) u.last
        (some ⟨⟨Y.crew b, univ, u.name⟩, entered ∅ C' G b ω.t u j, salt, none, False, False, False⟩), .ready, s₀.mine j)) :
    Ends X N late W code key υ ω h (fun _ w => Through C' ω b K s₀ u w.1) (tally E b u.last d) w := by
  choose! σ hσ sat using sat
  obtain ⟨-, -, zero⟩ := served_passes S.tied.joined.fine S.tied.course served len
  obtain ⟨j₀, h₀⟩ := card_pos.1 (show 0 < #(Y.crew b) by have := Passes.wide S.tied.joined.fine.ok C'.2 (b := b); exact Nat.zero_lt_of_lt this)
  obtain ⟨s, e, τ⟩ := w
  refine ends_seq (on_ask (z := .inr (.root u.last fun j => if j ∈ Y.crew b then d j else none)) nofun ?_)
  generalize hρ : (ω.x (.inr (.root u.last fun j => if j ∈ Y.crew b then d j else none)) : R.Dg) = ρ
  let B (j) (y : Option (R.Sight × Phase) × (R.Dg → Option (R.tallying ∅).commits.Seat) × Firm.Stage × Mine F) : Prop := y.1 = some (u, .committed) ∧
    (∃ full, y.2.1 u.last = some ⟨⟨Y.crew b, univ, u.name⟩, entered ∅ C' G b ω.t u j, σ j, some ρ, False, False, full⟩) ∧ y.2.2 = (.ready, s₀.mine j)
  refine ends_then (sweep (own b) (I := fun _ w => Kept b K k o s₀ w.1) (B := fun j y => y = (some (u, .committed), update (fun _ => none) u.last
    (some ⟨⟨Y.crew b, univ, u.name⟩, entered ∅ C' G b ω.t u j, σ j, none, False, False, False⟩), .ready, s₀.mine j))
    (D := fun j x y => x = some (entered ∅ C' G b ω.t u j, σ j) ∧ B j y) ?_ kept sat) ?_
  · rintro D ⟨s, e, τ⟩ j hj - a y
    have seat := congrArg (·.2.1 u.last) y
    simp only [update_self] at seat
    refine on_root (a.stands S hj (congrArg (·.2.2) y)) (congrArg (·.1) y) seat ⟨rfl, id⟩ ?_
    refine ⟨a, ⟨rfl, congrArg (·.1) y, ⟨τ.Others u.last (Y.crew b) j, ?_⟩, congrArg (·.2.2) y⟩, fun l hl => own_seat hl⟩
    simp [own, Committing.State.put]
  rintro m w ⟨kept, got⟩
  refine ends_then (sweep (own b) (I := fun D w => Kept b K k o s₀ w.1 ∧ (D.Nonempty → w.1.home.front.chosen b = some K)) (B := B)
    (D := fun j _ y => y.2.2.1 = .passed ∧ ∀ a ∈ Y.firm.attempts b, y.2.2.2 (some (.attempt a)) =
      { s₀.mine j (some (.attempt a)) with second := fun c _ => lifted (piecesOf C' (fun a => ω.o (.inr a)) s₀ b a) (u.first.1 a) c j })
    ?_ ⟨kept, fun z => absurd z not_nonempty_empty⟩ fun j hj => (got j hj).2) fun _ _ z => ends_pure ⟨z.1.1.whole, z.1.2 ⟨j₀, h₀⟩, z.1.1.has, z.2⟩
  rintro D ⟨s, e, τ⟩ j hj new ⟨a, -⟩ ⟨run, ⟨full, seat⟩, ready⟩
  have L {l} (hl : l ∈ Y.crew b) : (m l).getD 0 = (entered ∅ C' G b ω.t u l, σ l) := by rw [(got l hl).1]; rfl
  refine on_list (a.stands S hj ready) run seat (fun x hx => a.has ▸ (S.has j hj).2 x (named ▸ hx)) rfl ⟨id, id⟩ (L hj) (hρ.symm.trans (congrArg (fun x => ω.hash (.root u.last x)) (funext fun l => ?_)))
    ((sum_congr rfl fun l hl => by rw [L hl]).trans (zero ω.t)) ?_
  · dsimp only; split_ifs with hl
    exacts [by rw [L hl]; exact hσ l hl, rfl]
  · have can : s.home.front.stage j b = .ready ∧ K ⊆ (Y.firm.attempts b).toFinset ∧ ∀ K' ∈ s.home.front.chosen b, K' = K := ⟨congrArg (·.1) ready, S.sub, a.one⟩
    have fr : (passedBy C' ω s.home j b u).front = { s.home.front.move j b .passed with chosen := update s.home.front.chosen b (some K) } := by
      simp only [passedBy, named, Front.note, if_pos can]
    have ch : (passedBy C' ω s.home j b u).front.chosen b = some K := by rw [fr]; exact update_self ..
    refine ⟨⟨⟨a.known, a.offers, a.fixed, a.has, ?_, fun K' z => Option.some.inj (z.symm.trans ch), a.takers⟩, fun _ => ch⟩, ⟨?_, fun x hx => ?_⟩,
      fun l hl => (own_seat hl).trans ?_⟩
    · rintro (z | ⟨K', z, ne⟩)
      exacts [a.whole z, ne ((a.one K' z).trans named.symm)]
    · simp [own, closing, fr, Front.move]
    · simp only [own, closing, passedBy, update_self, if_pos hx, a.pieces, show s.home.mine j = _ from congrArg (·.2) ready]
    · simp only [own, closing, fr, Front.move, Track.put, update_of_ne hl]
      simp only [passedBy, update_of_ne hl]

/-! ## The rounds -/
variable (C' ω b K s₀ G) in
/-- The end of the rounds. -/
def Over (s : Hall R) : Prop := (∃ u : R.Sight, (∀ a ∈ Y.firm.attempts b, u.first.1 a = trueReply G.under a) ∧ Through C' ω b K s₀ u s) ∨
  (¬ s.split ∧ ¬ Clear ω.x ∧ R.blocks b ≠ none ∧ RobustTables.Witness.Run.Stopped b s.track)
theorem rounds_ends (S : Setup C' X key ω ε b K k o s₀ G) (n : ℕ) {m} (served : Served ∅ C' G b ω.w u) (len : u.said.length + n + 1 = Sight.rounds R b)
    (named : u.said = [] ∨ (u.said ≠ [] ∧ u.first.2 = K)) (hm : ∀ j ∈ Y.crew b, m j = message ∅ C' G b ω.w u j) (kept : Kept b K k o s₀ w.1)
    (talk : ∀ j ∈ Y.crew b, own b w j = (some (u, .talking), fun _ => none, .ready, s₀.mine j)) :
    Ends X N late W code key υ ω h (fun _ w => Over C' ω b K s₀ G w.1) (rounds E b K n u.said.length u.last m) w := by
  obtain ⟨j₀, h₀⟩ := card_pos.1 (show 0 < #(Y.crew b) by have := Passes.wide S.tied.joined.fine.ok C'.2 (b := b); exact Nat.zero_lt_of_lt this)
  induction n generalizing u m w
  all_goals
    let u' : R.Sight := ω.next u (collect R b u.said.length K m)
    have served' : Served ∅ C' G b ω.w u' := by
      have := served.reply K (ω.coins u (collect R b u.said.length K m)).1 (ω.coins u (collect R b u.said.length K m)).2 (by omega) S.sub
      rwa [← collect_congr (X := Y.firm) (m := m) hm] at this
    have len' : u'.said.length = u.said.length + 1 := by simp [u', Point.next]
    have named' : u'.said ≠ [] ∧ u'.first.2 = K := by
      refine ⟨by simp [u', Point.next], ?_⟩
      obtain ⟨g, g', _ | ⟨y, said⟩⟩ := u
      exacts [rfl, (named.resolve_left nofun).2]
    have due : u.Takes b (collect R b u.said.length K m) := takes_collect (by omega) S.sub m
    let B (j) (y : Option (R.Sight × Phase) × (R.Dg → Option (R.tallying ∅).commits.Seat) × Firm.Stage × Mine F) : Prop :=
      y = (some (u, .talking), fun _ => none, .ready, s₀.mine j)
    obtain ⟨s, e, τ⟩ := w
    simp only [rounds, round, LawfulMonad.bind_assoc, pure_bind]
    refine ends_seq (on_ask (z := .inl (.step (u.said.length + 1) u.last (collect R b u.said.length K m))) nofun ?_)
  case zero =>
    have go : ¬ ω.Stops u (collect R b u.said.length K m) := by
      rintro ⟨⟨g, e⟩, -⟩
      unfold collect at e; unfold Sight.rounds at len
      cases hl : R.blocks b <;> simp only [hl, Option.elim, Option.getD, List.length_nil] at e len <;> split_ifs at e <;> omega
    refine ends_then (sweep (own b) (I := fun _ w => Kept b K k o s₀ w.1) (B := B) (D := fun j x y => ∃ salt,
      x.bind Sum.getRight? = some (ω.hash (.commit u'.last j (entered ∅ C' G b ω.t u' j) salt)) ∧ y = (some (u', .committed), update (fun _ => none) u'.last
        (some ⟨⟨Y.crew b, univ, u'.name⟩, entered ∅ C' G b ω.t u' j, salt, none, False, False, False⟩), .ready, s₀.mine j)) ?_ kept talk)
      fun x w z => (tally_ends S served' (by omega) named'.2 z.1 z.2).mono fun _ _ t =>
        .inl ⟨u', (served_passes S.tied.joined.fine S.tied.course served' (by omega)).1, t⟩
    rintro D ⟨s, e, τ⟩ j hj - a y
    refine on_last (a.stands S hj (congrArg (·.2.2) y)) (congrArg (·.1) y) due go (by omega) hj (congrFun (congrArg (·.2.1) y) _) fun salt => ?_
    refine ⟨a.put .., ⟨salt, rfl, Prod.ext (by simp [own, Track.put, u']) (Prod.ext (funext fun κ => ?_) (congrArg (·.2.2) y))⟩,
      fun l hl => (own_seat hl).trans (own_put hl)⟩
    by_cases c : κ = u'.last
    · subst c; simp [own, Committing.State.put, u']
    · simpa [own, Committing.State.put, show κ ≠ (ω.next u (collect R b u.said.length K m)).last from c, c] using congrArg (·.2.1 κ) y
  case succ n ih =>
    by_cases stop : ω.Stops u (collect R b u.said.length K m)
    · refine ends_then (sweep (own b) (I := fun _ w => Kept b K k o s₀ w.1) (B := B) (D := fun j x y => x = none ∧ y.1 = some (u', .over)) ?_ kept talk)
        fun x w z => ?_
      · rintro D ⟨s, e, τ⟩ j hj - a y
        exact on_stop (a.stands S hj (congrArg (·.2.2) y)) (congrArg (·.1) y) due stop ⟨a.put .., ⟨rfl, by simp [own, Track.put, u']⟩, fun l hl => own_put hl⟩
      · rw [if_neg fun c => c j₀ h₀ (z.2 j₀ h₀).1]
        refine ends_pure (.inr ⟨z.1.whole, fun c => c _ _ _ stop.2, fun c => by simp [Sight.rounds, c] at len, j₀, _, (z.2 j₀ h₀).2, (collect R b u.said.length K m, (ω.coins u (collect R b u.said.length K m)).2), ?_, stop⟩)
        simp [u', Point.next]
    · refine ends_then (sweep (own b) (I := fun _ w => Kept b K k o s₀ w.1) (B := B) (D := fun j x y => x = some (.inl (message ∅ C' G b ω.w u' j)) ∧
        y = (some (u', .talking), fun _ => none, .ready, s₀.mine j)) ?_ kept talk) fun x w z => ?_
      · rintro D ⟨s, e, τ⟩ j hj - a y
        exact on_reply (a.stands S hj (congrArg (·.2.2) y)) (congrArg (·.1) y) due stop (by omega)
          ⟨a.put .., ⟨rfl, Prod.ext (by simp [own, Track.put, u']) (congrArg (·.2) y)⟩, fun l hl => own_put hl⟩
      · rw [if_pos fun j hj => by rw [(z.2 j hj).1]; nofun]
        have := ih (m := fun j => ((x j).bind Sum.getLeft?).getD (m j)) served' (by omega) (.inr named') (fun j hj => by rw [(z.2 j hj).1]; rfl) z.1
          fun j hj => (z.2 j hj).2
        rwa [len'] at this

theorem serves : Serves := by
  rintro p F Y C' E R _ _ Q A X N late W code key υ h ω ε b K H k o x ⟨s, e, τ⟩ bh T sub inH ⟨runs, takers, holds, ⟨v₀, named₀, share₀⟩, track, whole, chosen, tallies⟩
  dsimp only at runs takers holds share₀ track whole chosen tallies
  subst tallies
  refine ends_seq (on_fix (ends_seq (on_offer ⟨by simp, by simp [track], takers⟩ fun μ => ?_)))
  let r (a : Name) := if a ∈ H then piecesOf C' (fun a => ω.o (.inr a)) s.home b a else 0
  let v (a : Name) := if a ∈ H then v₀ a else 0
  let named (a : Name) := if a ∈ H then named₀ a else {}
  have share : Share C' R b H v named s.home.mine := fun j hj a ha m => by simpa only [v, named, if_pos m] using share₀ j hj a ha m
  have read {j} (hj : j ∈ Y.crew b) : readPieces s.home j (piecesOf C' (fun a => ω.o (.inr a)) s.home b) = r := funext fun a => by
    by_cases ha : a ∈ Y.firm.attempts b
    · exact if_congr (holds j hj a ha) rfl rfl
    · simp only [readPieces, r, piecesOf, if_neg ha, ite_self]
  let G : R.Ground := ⟨⟨v, key.2, fun a => ∑ U, r a U⟩, k, { o with r := coverAt R r }, μ, named⟩
  have S : Setup C' X key ω ε b K k (o, μ) s.home G := by
    refine ⟨T, sub, fun j hj => ⟨(runs j hj).1.2, fun a ha => (holds j hj a (List.mem_toFinset.1 (sub ha))).2 (inH ha)⟩, fun j hj u => ?_⟩
    rw [read hj]
    refine ownForms p F Y ∅ C' E R X code N ε T key k (o, μ) r (readPoints s.home j) v named b j u fun a ha => ?_
    by_cases m : a ∈ H
    · have own : readPoints s.home j (some (.attempt a)) = s.home.mine j (some (.attempt a)) := if_pos fun z hz => Option.some.inj hz ▸ (holds j hj a ha).2 m
      simp only [Ground.nonce, ground, own]
      exact Prod.ext (funext fun i => (Points.fill_mem (R.isSlot _) _ _ (mem_singleton_self j)).trans ((share j hj a ha m).1 i))
        (funext fun i => congrArg R.twice ((Points.fill_mem (T.joined.fine.ok.rings.slots _).2.2 _ _ (mem_singleton_self j)).trans ((share j hj a ha m).2 i)))
    · have own : readPoints s.home j (some (.attempt a)) = {} := if_neg fun z => m ((holds j hj a ha).1 (z _ rfl))
      simp [Ground.nonce, ground, own, v, named, if_neg m, Points.fill]
  refine ends_seq (on_ask (z := .inl (.name (b, x))) (fun _ _ e => by cases e; simp) ?_)
  refine ends_then (sweep (own b) (I := fun _ w => Kept b K k (o, μ) s.home w.1 ∧ w.2.1 = e ∧ w.1.home.under = s.home.under)
    (B := fun j y => y = (none, fun _ => none, .ready, s.home.mine j))
    (D := fun j x' y => x' = some (message ∅ C' G b ω.w (ω.opening b x) j) ∧ y = (some (ω.opening b x, .talking), fun _ => none, .ready, s.home.mine j)) ?_
    ⟨⟨by simp [track], by simp, rfl, rfl, whole, by simp [chosen], rfl⟩, rfl, rfl⟩ fun j hj => ?_) fun m w z => ?_
  · rintro D ⟨s', _, τ⟩ j hj - ⟨a, rfl, un⟩ y
    exact on_start bh (a.stands S hj (congrArg (·.2.2) y)) (congrArg (·.1) y) (un ▸ (runs j hj).2)
      ⟨⟨a.put .., rfl, un⟩, ⟨rfl, Prod.ext (by simp [own, Track.put]) (congrArg (·.2) y)⟩, fun l hl => own_put hl⟩
  · exact Prod.ext (by simp [own, track]) (Prod.ext rfl (Prod.ext (runs j hj).1.1 rfl))
  have pos : 0 < Sight.rounds R b := by rw [Sight.rounds]; cases R.blocks b <;> simp
  refine (rounds_ends (u := ω.opening b x) S _ (.start _ _) (by simp only [Point.opening, List.length_nil]; omega) (.inl rfl)
    (fun j hj => by rw [(z.2 j hj).1]; rfl) z.1.1 fun j hj => (z.2 j hj).2).mono ?_
  rintro - w (⟨u, first, whole, chosen, has, all⟩ | ⟨whole, met, stop⟩)
  · suffices z : Passed C' key b K H w.1 from ⟨⟨whole, .inl z⟩, fun _ => z⟩
    refine ⟨chosen, fun j hj => (all j hj).1, has ▸ holds, v, named, r, fun j hj a ha m => ?_, fun j hj a ha m c => ?_⟩
    · rw [(all j hj).2 a ha]; exact share j hj a ha m
    · rw [(all j hj).2 a ha, first a ha]; simp only [r, if_pos m]; rfl
  · exact ⟨⟨whole, .inr stop⟩, fun c => absurd c met⟩

end RobustTables.Chain.Witness.Played
