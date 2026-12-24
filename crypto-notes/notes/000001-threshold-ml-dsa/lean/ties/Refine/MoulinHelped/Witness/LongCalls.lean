import Refine.MoulinHelped.Witness.BriefCalls
import Refine.MoulinHelped.Witness.LongClaim
open MoulinMajority MoulinHelped
/-! # What the calls around a six-round phase keep -/
noncomputable section
namespace Refine.Helped
open Classical Finset Shared.Games Moulin.Proof Common moulin_majority Aeneas.Std
variable {G : MoulinHelped.Setup} {k : MoulinHelped.Kit G} {X : Tables} {w : World G} {u : Fin 2 → Fin 64 → Fin 256}

theorem PlaysOn.up {w₀ log} (h : PlaysOn k X w₀ log w) : PlaysOn (kitUp k) X w₀.up (log.map entryUp) w.up := by
  induction h with
  | none => exact .none
  | step x u _ ih => rw [List.map_cons, ← (move_up x).1, ← (move_up x).2]; exact ih.step _ u
theorem repliesTo_up (log : Log G) (c : ℕ) : Log.repliesTo (log.map entryUp) c = log.repliesTo c := by
  rw [Log.repliesTo, List.filterMap_map]
  exact congrArg (fun f => (List.filterMap f log).reverse) (funext fun ⟨x, _⟩ => by cases x <;> rfl)
/-- Session i is a six-round phase on the batch b. -/
def Phasing (w : World G) (i b : ℕ) : Prop := ∃ e ∈ w.sessions[i]?, ∃ s, e.stands = .signs b s
theorem sign_cases {c r} (kind : part r 3 ≠ [1]) : let w' := (World.move k X u (.sign c r) w).2
    ((∀ i b, Phasing w i b → Phasing w' i b) ∧ w.signed ⊆ w'.signed) ∧
      (w'.sessions.length = w.sessions.length ∨ Phasing w' w.sessions.length c ∧ ∃ e ∈ w.sessions[c]?, (e, r) ∈ w'.signed) := by
  simp only [World.move]
  split
  swap; · exact ⟨⟨fun _ _ h => h, fun _ h => h⟩, .inl rfl⟩
  unfold World.sign
  split
  swap; · exact ⟨⟨fun _ _ h => h, fun _ h => h⟩, .inl rfl⟩
  rename_i j t base b₀ i₀ he
  have put (s) (i b) (h : Phasing w i b) : Phasing (w.put c ⟨j, t, base, .ready b₀, i₀⟩ s) i b := by
    obtain ⟨e, a, x, st⟩ := h
    exact ⟨e, (List.getElem?_set_ne fun v => by subst v; cases he.symm.trans a; cases st).trans a, x, st⟩
  have last (x y : Session G) : (w.sessions.set c x ++ [y])[w.sessions.length]? = some y := by simp
  dsimp only
  rw [if_neg kind]
  refine after_cases (P := fun z => ((∀ i b, Phasing w i b → Phasing z.2 i b) ∧ w.signed ⊆ z.2.signed) ∧ (z.2.sessions.length = w.sessions.length ∨
    Phasing z.2 w.sessions.length c ∧ ∃ e ∈ w.sessions[c]?, (e, r) ∈ z.2.signed)) ⟨⟨fun _ _ h => h, fun _ h => h⟩, .inl rfl⟩ ?_
  rintro ⟨⟨s, m⟩ | _, b'⟩
  · exact ⟨⟨fun i b h => let ⟨e, u, st⟩ := put (.ready b') i b h; ⟨e, (List.getElem?_append_left (List.getElem?_eq_some_iff.1 u).1).trans u, st⟩,
      List.subset_cons_self ..⟩, .inr ⟨⟨_, last .., _, rfl⟩, _, he, List.mem_cons_self⟩⟩
  · exact ⟨⟨put _, fun _ h => h⟩, .inl (by simp [World.put])⟩

/-! ## A batch stands on a share of its own party -/
def Session.Own (e : Session G) : Prop := ∀ z ∈ e.base, part e.task 1 ≠ [3] → z.party = e.party
theorem own_put (h : ∀ e ∈ w.sessions, e.Own) {c s} {e : Session G} (he : e.Own) : ∀ x ∈ w.sessions.set c { e with stands := s }, x.Own :=
  fun x m => (List.mem_or_eq_of_mem_set m).elim (h x) fun v => v ▸ he
theorem own_add {l : List (Session G)} (h : ∀ e ∈ l, e.Own) {e : Session G} (he : e.Own) : ∀ x ∈ l ++ [e], x.Own :=
  fun x m => (List.mem_append.1 m).elim (h x) fun v => List.mem_singleton.1 v ▸ he
theorem Plays.own {log} (h : Plays k X log w) : ∀ e ∈ w.sessions, e.Own := by
  induction h with
  | first => exact fun _ m => absurd m List.not_mem_nil
  | @step log w x u _ ih =>
    let P (r : Option Bytes × World G) : Prop := ∀ e ∈ r.2.sessions, e.Own
    cases x <;> simp only [World.move]
    case ora | fn => exact ih
    case committee => unfold World.register; split; exacts [after_cases (P := P) ih (by rintro (_ | _) <;> exact ih), ih]
    case start j task =>
      split
      swap; · exact ih
      unfold World.start
      split
      · exact ih
      dsimp only
      split
      · split; exacts [after_cases (P := P) ih (by rintro (⟨_, _⟩ | _); exacts [own_add ih nofun, ih]), ih]
      split
      · exact ih
      rename_i x _ hx
      split
      · split
        · rename_i c
          refine after_cases (P := P) ih ?_
          rintro (⟨_, _⟩ | _)
          exacts [own_add ih fun z m _ => by cases hx.symm.trans m; have := List.find?_some hx; exact (of_decide_eq_true this).2.2 c, ih]
        · exact ih
      · rename_i n3
        have go {σ : Type} {f : σ → Stands} {b} (r : Result (core.result.Result (σ × alloc.vec.Vec U8) Abort)) {v : World G} (e : v.sessions = w.sessions) : P (v.after r fun
            | .Ok (s, m) => (some (Rust.bytes m.val), { v with sessions := v.sessions ++ [⟨j, task, b, f s, none⟩] }) | .Err a => (heard a, v)) :=
          have iv : ∀ x ∈ v.sessions, x.Own := e ▸ ih
          after_cases (P := P) iv (by rintro (⟨_, _⟩ | _); exacts [own_add iv fun _ _ c => absurd c n3, iv])
        split
        · exact ih
        · split_ifs; exacts [ih, go _ rfl, go _ rfl, ih]
    case reply c y =>
      split
      swap; · exact ih
      unfold World.reply
      split
      · exact ih
      rename_i e he
      have put {s} := own_put (c := c) (s := s) ih (ih e (List.mem_of_getElem? he))
      have round {id v} : P (w.round X c e id y v) := by
        have two {b : ℕ} {e' : Session G} {b' s} (hb : w.sessions[b]? = some e') :
            ∀ x ∈ (World.put { w with sessions := w.sessions.set b { e' with stands := b' } } c e s).sessions, x.Own :=
          own_put (w := { w with sessions := w.sessions.set b { e' with stands := b' } }) (own_put ih (ih _ (List.mem_of_getElem? hb))) (ih e (List.mem_of_getElem? he))
        rcases e with ⟨j, t, base, st, i⟩
        cases st <;> simp only [World.round]
        case key | move | batch =>
          refine after_cases (P := P) ih ?_
          rintro ⟨(_ | ⟨_ | _, _⟩) | _, _⟩ <;> exact put
        case confirmKey | confirmMove =>
          refine after_cases (P := P) ih ?_
          rintro (_ | _) <;> exact put
        case signs | briefs =>
          split
          · rename_i hb
            refine after_cases (P := P) ih ?_
            rintro ⟨(_ | _) | _, _, _⟩ <;> exact two hb
          · exact ih
        all_goals exact ih
      dsimp only
      split
      · exact put
      · dsimp only
        split
        · intro x m
          obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 m
          rw [List.getElem?_modify] at hi
          obtain ⟨x', hx', rfl⟩ := Option.map_eq_some_iff.1 hi
          have := round x' (List.mem_of_getElem? hx')
          split <;> exact this
        · exact round
    case stop c =>
      unfold World.stop
      split
      · exact ih
      rename_i e he
      have put {s} := own_put (c := c) (s := s) ih (ih e (List.mem_of_getElem? he))
      split
      exacts [after_cases (P := P) ih fun _ => put, ih, put]
    case sign c r =>
      split
      swap; · exact ih
      unfold World.sign
      split
      swap; · exact ih
      rename_i he
      have own := ih _ (List.mem_of_getElem? he)
      dsimp only
      split <;> refine after_cases (P := P) ih ?_ <;> rintro ⟨⟨_, _⟩ | _, _⟩
      exacts [own_add (own_put ih own) own, own_put ih own, own_add (own_put ih own) own, own_put ih own]

/-- A session whose steps keep a batch stands as a ready batch on a stored share, and its attempt 0 holds the points of the steps. -/
theorem Tied.ready {Signs n t s} (T : Tied k X Short.Ready Signs n w t s) {c i : ℕ} {e : Session G} {r : Seen G} {l : Link G} {a : OnlineRun G} {p : ReadyBatch} {img}
    (he : w.sessions[c]? = some e) (hr : t.2[c]? = some r) (nd : r.dropped = false) (hl : s.1.1.links[c]? = some l) (hi : l.runBelow = .inr i)
    (ha : s.1.2.2.2.runs[i]? = some a) (hp : a.result = some (some p)) (im : p.image 0 = some img) :
    ¬ Keying e.task ∧ (∃ z ∈ e.base, ∃ y v, (z, y, v) ∈ w.shares.zip (s.1.1.stored.zip s.1.2.2.2.stored)) ∧
      ∃ x b, e.stands = .ready x ∧ x.batch.attempts.val[0]? = some (some b) ∧ (a.party ∈ a.transcript.task.signers →
        ∀ y z, moulin_helped.deposit.Ready.help_long (X := X.ext) x y z = .ok (.Err .Task, x)) ∧ AttemptHolds b (a.own.2 (.nonce 0)) img := by
  have S := (T.sessions c e r he hr).2.2.2.2
  have kept : ¬ Unkept c s := fun un => by simpa [hp] using un l _ a hl hi ha
  have shut (h : r.dropped = true ∨ ShutAt c s.1.1 ∧ Unkept c s) : False := h.elim (by simp [nd]) fun h => kept h.2
  have tr {δ : Type} {ready} {g : Stage G (Last δ)} (h : Tracks X w s ready c e r g) : False := by
    cases g
    exacts [let ⟨_, _, _, _, _, u, _⟩ := h; kept u, let ⟨_, _, _, _, _, u, _⟩ := h; kept u, shut h]
  obtain ⟨x, rd⟩ : ∃ x, e.stands = .ready x := by
    rw [StandTie] at S
    revert S
    cases e.stands
    case key => rintro ⟨-, _, _, -, -, -, h⟩; exact (tr h).elim
    case move => rintro ⟨-, -, _, _, -, -, -, h⟩; exact (tr h).elim
    case batch => rintro ⟨-, -, _, _, -, -, h, -⟩; exact (tr h).elim
    case confirmKey | confirmMove => rintro ⟨-, _, -, _, -, h, -⟩; exact (tr h).elim
    case ready b => exact fun _ => ⟨b, rfl⟩
    case signs | briefs =>
      rintro ⟨-, -, _, -, _, -, ⟨dr, -⟩ | ⟨_, _, _, _, _, -, -, -, -, -, h, -⟩⟩
      exacts [absurd (nd.symm.trans dr) nofun, (tr h).elim]
    case ended => exact fun h => (shut h).elim
  refine ⟨?_, (T.batch he rd hr nd hl hi ha hp im).1, x, ?_⟩
  all_goals
    unfold StandTie at S
    rw [rd] at S
  · exact S.1
  obtain ⟨-, -, ⟨dr, -⟩ | ⟨-, H, keep, p', l', R', ⟨l₁, i₁, a₁, h1, -, -, h2, h3, e3, ow, e4, h4, -⟩, -⟩⟩ := S
  · exact absurd (nd.symm.trans dr) nofun
  cases hl.symm.trans h1; cases hi.symm.trans h2; cases ha.symm.trans h3; cases hp.symm.trans h4
  have other (m : a.party ∈ a.transcript.task.signers) (y z) : moulin_helped.deposit.Ready.help_long (X := X.ext) x y z = .ok (.Err .Task, x) := by
    obtain ⟨c, ec, hc⟩ := Short.wraps.among R'
    obtain rfl := hc.2 (e3 ▸ e4 ▸ m)
    obtain ⟨_, R, -⟩ := R'
    obtain ⟨_, e, rfl⟩ := WP.spec_imp_exists (Sign.by_role (X := X) y z false true ec R.batch.toLoaded.party (Q := (· = (.Err .Task, x))) nofun fun _ => rfl)
    exact e
  obtain ⟨pub, R, -⟩ := R'
  obtain ⟨-, o, e1, e2⟩ := ow
  have same : keep (.nonce 0) = a.own.2 (.nonce 0) := by
    rw [e1, e2, repaid, DepositPad.ready, DepositPad.ready, Function.update_of_ne (by simp), Function.update_of_ne (by simp), Function.update_of_ne (by simp)]
  have lt : 0 < x.batch.attempts.val.length := R.batch.count ▸ Nat.pos_of_ne_zero fun v => by rw [R.batch.beyond 0 v.le] at im; cases im
  have at0 := R.batch.attempts 0 lt
  rw [im] at at0
  rw [List.getElem?_eq_getElem lt, ← same]
  generalize x.batch.attempts.val[0] = o at at0
  cases at0 with | some h => ?_
  refine ⟨_, rd, rfl, other, h.mask nofun, ?_, h.image⟩
  have e := h.statistic nofun
  rw [HoldsP, Rust.nats] at e ⊢
  rw [List.map_take, e, ← List.map_take, List.take_range, show min 2816 3072 = 2816 from rfl]
  exact List.map_congr_left fun i u => by simp only [ofP, Gate.gateOf, if_pos (List.mem_range.1 u)]
end Refine.Helped
