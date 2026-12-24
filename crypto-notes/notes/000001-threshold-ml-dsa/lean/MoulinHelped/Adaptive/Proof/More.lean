import MoulinHelped.Adaptive.Proof.MoreLeft
/-! # One more party leaves the set that the simulator is told -/
open Common Moulin.Proof.Box MoulinMajority.IdealSigner
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.More
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {g : Oracles} {P D D' F : Finset (Party G)} {i j : Party G} {Sx Sp : ℕ → ℕ → Prop} {ω ω' ω₁ ω₁' : ℕ → Coins G} {tot : Tot G}
  {z z' z₁ z₁' z₂ zf : Stand G} {n n' n₁ n₁' nf : Notes G} {l l' l₁ l₁' lf : List KeyState} {τ : Calls} {w w₁ : World G} {s s' s₁ : State G}
  {who who₁ whof : Who G} {C C' : Crowd G} {d d' : Transcript G} {t : Turn G} {u : Start G} {Cl Cl' : Transcript G → Prop} {y : Moved G}
variable {H : Story (Act.Reply (G := G)) IdealSigner.Call.Reply (List KeyState)} {ω₀ : ℕ → Coins G} {bd : Transcript G → Table G}

variable (g P j Sx Sp ω ω' tot ω₀ bd zf nf whof lf) in
/-- All that is known of the end of the left run and of the right draws. -/
structure Aims : Prop where
  goal : Goal g P j Sx (now ω nf) ω₀ tot zf nf lf
  sum : ∀ no, tot no = totals' nf no + owing g P zf nf lf no
  same : ∀ k, shorn (ω' k) = shorn (ω₀ k)
  scope : Scope Sx Sp (insert j P) zf
  last : Lane g Sx Sp ω (insert j P) zf nf whof lf
  deal : Dealt' g P j ω ω' bd zf nf whof
variable (g P j Sx Sp ω' tot bd zf nf) in
/-- The right run beside the left one. -/
structure Right (z : Stand G) (n : Notes G) (who : Who G) (l : List KeyState) (z' : Stand G) (n' : Notes G) (l' : List KeyState) : Prop where
  lane : Lane g Sx Sp ω' P z' n' who l'
  near : Near P j (now ω' n') tot z n z' n'
  fast : Abreast g P j bd zf nf z n z' n'
  lag : Lag (onBlocks Sx) l l'
theorem Near.crowds (near : Near P j ω' tot z n z' n') : crowds z'.w = crowds z.w := by rw [near.w, crowds_redo]
theorem Near.committed (near : Near P j ω' tot z n z' n') : z'.w.committed = z.w.committed := by rw [near.w]; rfl
theorem Near.fast (near : Near P j ω' tot z n z' n') : z'.s.fast = z.s.fast := by rw [near.s]; rfl
theorem Near.same_fallen (near : Near P j ω' tot z n z' n') : z'.fallen = z.fallen := congrArg List.toFinset near.falls
theorem Abreast.keys (h : Abreast g P j bd zf nf z n z' n') : z'.links.map (·.1) = z.links.map (·.1) := by
  rw [h.links, List.map_map]; rfl
theorem Near.mover (near : Near P j ω' tot z n z' n') (x : Act G) : mover z' x = mover z x := by
  have (c : ℕ) : z'.s.runs[c]?.map (·.party) = z.s.runs[c]?.map (·.party) := by
    rw [near.s]; simp only [lifted, List.getElem?_map, Option.map_map]; rfl
  unfold More.mover
  split <;> first | exact this _ | rfl
theorem Form.twin {x r} (aims : Aims g P j Sx Sp ω ω' tot zf nf lf whof ω₀ bd) (h : Left g P j Sx Sp ω z n who l) (f : Form g P j ω z n l x r τ z₁ n₁ l₁)
    (keeps : Keeps g Sx j z₁ n₁ (who.next z x z₁) l₁ zf nf whof lf) (ahead : Toward g P Sx zf nf z₁ n₁ l₁)
    (right : Right g P j Sx Sp ω' tot zf nf bd z n who l z' n' l') : ∃ z₁' n₁' τ' l₁',
    Goes (box G g) (machine ω' P x ((z', n'), false, who)) l' τ' (r, (z₁', n₁'), false, who.next z x z₁) l₁' ∧ seen τ' = seen τ ∧
      Right g P j Sx Sp ω' tot zf nf bd z₁ n₁ (who.next z x z₁) l₁ z₁' n₁' l₁' := by
  obtain ⟨fit, out, bears, last, -⟩ := id aims.goal
  have scope := aims.scope.back keeps.onward
  obtain ⟨left₁, keeps₁, back⟩ := f.left fit bears h scope
  have fallen := right.near.same_fallen
  have may (i) : z'.May i ↔ z.May i := by rw [Stand.May, fallen]; rfl
  have goal := aims.goal.shift (ω₁ := now ω n) (ω₁' := now ω' n') (fun k => (h.lane.drawn.shorn k).trans (aims.last.drawn.shorn k).symm)
    fun k => (right.lane.drawn.shorn k).trans (aims.same k)
  have sub : z.fallen ⊆ P := h.inv.sub
  cases f with
  | @refused i m =>
    rw [h.lane.drawn.next h.lane.neat _ rfl]
    refine ⟨z', n', [], l', ?_, rfl, right⟩
    rw [fall_refused (mt (may i).1 m), right.lane.drawn.next right.lane.neat _ rfl]
    exact goes_pure.2 ⟨rfl, rfl, rfl⟩
  | @fall i hi m =>
    have t₀ := back _ _ ahead
    obtain ⟨e, near⟩ := fall_right goal h.inv hi ⟨t₀.grows, t₀.moved⟩ right.near (by
      simp only [Stand.history, right.fast.links, List.filter_map, List.map_map, Function.comp_def, Pi.add_apply,
        fun d a => aims.deal.away d a i (.inr hi), fun d a => aims.deal.away d i a (.inl hi), add_zero])
    obtain ⟨lane, e', -⟩ := fall_lane right.lane hi ((may i).2 m)
    rw [(fall_lane h.lane (mem_insert_of_mem hi) m).2.1]
    refine ⟨z'.without i, n', [], l', ?_, rfl, lane, near, ⟨right.fast.links, right.fast.masks, right.fast.sent⟩, right.lag⟩
    rw [fall_told hi ((may i).2 m), e, e']
    exact goes_pure.2 ⟨rfl, rfl, rfl⟩
  | @move x _ _ _ _ _ go ok =>
    have up : z'.fallen ∪ P = P := union_eq_right.2 (fallen ▸ sub)
    by_cases old : Four x
    · obtain ⟨t, rfl⟩ := four_turn old
      obtain ⟨z₁', n₁', τ', l₁', go', near, side, lag⟩ := turn_twin fit out bears h.lane h.said sub go aims.scope aims.last keeps aims.deal
        right.lane aims.sum right.near right.fast right.lag
      obtain ⟨lane, sn', ew, -⟩ := turn_lane fit bears (subset_insert j P) right.lane go' (scope.near near.crowds near.s)
      have e : who.next z' (.move t.move) z₁' = who.next z (.move t.move) z₁ := by
        unfold Who.next; rw [right.fast.keys, side.keys, right.near.mover]
      refine ⟨z₁', n₁', τ', l₁', goes_move.2 ⟨up.symm ▸ go', ?_, e.symm⟩, sn'.trans (turn_lane fit bears subset_rfl h.lane go scope).2.1.symm,
        e ▸ lane, near, side, lag⟩
      simpa using not_spoils (congrArg World.committed ew)
    · have go₀ := moveAt_congr (ω₁ := now ω n) x (now_next n) ▸ go
      obtain ⟨-, later, -, calls⟩ := old_left old fit bears h.inv h.lane.neat go₀ ok scope.six'
      obtain ⟨z₁', n₁', go', near, ok'⟩ := old_twin old goal h.inv h.lane.neat go₀ ok scope.six' ⟨ahead.grows, ahead.moved⟩ right.near
        (h.every _ fun _ _ => id).early (keeps.onward.lasts last)
      rw [moveAt_congr (ω := ω') x (now_next n')] at go'
      obtain ⟨τ', l₁', go', sn, names, lag⟩ := go'.lag right.lag h.lane.boxed.tame right.lane.boxed.tame scope.few (fun _ _ => scope.sub _ _)
        fun c hc => (calls c hc).1
      have framed := old_framed old go
      have framed' := old_framed old go'
      have count := go'.count right.lane.drawn.length
      have len : n₁'.coins.length = n₁.coins.length := by rw [near.coins, left₁.lane.drawn.length]; simp
      obtain ⟨lane, same, e, -⟩ := old_lane fit bears (subset_insert j P) right.lane go' (scope.near near.crowds near.s) framed' count
        (by unfold Drift; rw [right.near.committed, right.near.moved, near.moved]; exact later.drift)
        (by rw [near.moved, near.committed, len]; exact left₁.lane.recs) (fun c hc => by
          have m : c.1 ∈ τ'.map (·.1) := List.mem_map_of_mem hc
          obtain ⟨c', hc', e⟩ := List.mem_map.1 (names ▸ m)
          rw [right.near.committed, ← e]; exact calls c' hc')
      have e₀ := h.lane.drawn.next h.lane.neat (.move x) framed.links
      rw [e₀]
      refine ⟨z₁', n₁', τ', l₁', goes_move.2 ⟨up.symm ▸ go', by simpa using ok', e.symm⟩, sn, lane, same.symm ▸ near,
        ⟨by rw [framed'.links, framed.links]; exact right.fast.links, by rw [framed'.notes.1, framed.notes.1]; exact right.fast.masks, fun d i => ?_⟩, lag⟩
      rw [framed'.notes.2.1, right.fast.sent, State.Marked, State.Marked, framed.fast]
theorem Runs.twin (aims : Aims g P j Sx Sp ω ω' tot zf nf lf whof ω₀ bd) {u u'} (h : Runs (box G g) (machine ω (insert j P)) u H u')
    (e : u' = (((zf, nf), false, whof), lf)) (left : Left g P j Sx Sp ω u.1.1.1 u.1.1.2 u.1.2.2 u.2)
    (right : Right g P j Sx Sp ω' tot zf nf bd u.1.1.1 u.1.1.2 u.1.2.2 u.2 z' n' l') :
    ∃ H' zf' nf' lf', Runs (box G g) (machine ω' P) (((z', n'), false, u.1.2.2), l') H' (((zf', nf'), false, whof), lf') ∧
      Story.seen Quiet bare H' = Story.seen Quiet bare H ∧ Right g P j Sx Sp ω' tot zf nf bd zf nf whof lf zf' nf' lf' := by
  induction h generalizing z' n' l' with
  | nil => subst e; exact ⟨[], z', n', l', .nil _, rfl, right⟩
  | @cons u x r τ s l H u' go rest ih =>
    subst e
    obtain ⟨⟨⟨z, n⟩, b, who⟩, l₀⟩ := u
    obtain ⟨⟨z₁, n₁⟩, b₁, who₁⟩ := s
    obtain rfl : b₁ = false := rest.fallen.2 rfl
    obtain rfl : b = false := go.fallen.2 rfl
    obtain ⟨fit, -, bears, last, -⟩ := id aims.goal
    obtain ⟨f, rfl⟩ := go.form (rest.fallen.1.trans last.subset)
    obtain ⟨t₁, neat₁, -⟩ := f.neat fit left.lane.tidy left.lane.neat
    have left₁ := (f.left fit bears left (aims.scope.back (rest.neat fit rfl last.subset t₁ neat₁).2)).1
    obtain ⟨-, keeps, ahead⟩ := rest.left fit bears rfl last.subset aims.scope left₁
    obtain ⟨z₁', n₁', τ', l₁', go', sn, right'⟩ := f.twin aims left keeps ahead right
    obtain ⟨H', zf', nf', lf', rest', sn', done⟩ := ih rfl left₁ right'
    refine ⟨_, zf', nf', lf', .cons go' rest', ?_, done⟩
    simp only [Story.seen, List.map_cons] at sn' ⊢
    rw [sn', show Talk.seen Quiet bare τ' = _ from sn]
theorem loose_after (t : Task G) (no : ℕ) : loose Sx t.afterCommit no = loose Sx t no := by
  rcases t with _ | ⟨S, key, K, _ | k, w, b⟩ | _ <;> rfl
theorem count_after (t : Task G) : t.afterCommit.macCount = t.macCount := @Task.after_guards noBad G t
theorem law_shorn {c c' : Coins G} (e : shorn c' = shorn c) : coinLaw G c' = coinLaw G c := by rw [shorn_eq e, coinLaw_round]
theorem core (patches : Patch.Patches) : Core := by
  intro G g P j fit out bears ω H z n who l run last room
  have scope := scope_last fit bears (run.neat fit rfl last.subset Stand.tidy_init neat_start).1 room
  generalize Six (insert j P) z = Sx at scope
  generalize (fun no k => Sx no k ∨ Brief (insert j P) z no k) = Sp at scope
  have first : Left g P j Sx Sp ω .init { coins := [], moved := [] } (fun _ => none) [] :=
    ⟨(old_start (ω' := ω) (tot := ⟨0, 0, 0⟩)).1, lane_start.1, (lane_start (Sx := Sx) (Sp := Sp) (ω := ω)).2,
      fun _ _ => (old_start (ω' := ω) (tot := ⟨0, 0, 0⟩)).1⟩
  obtain ⟨⟨inv, lane, said, -⟩, -⟩ := run.left fit bears rfl last.subset scope first
  have chain := chain_shut fit bears (subset_insert j P) lane.neat scope
  obtain ⟨ω₀, tot, sum, pact, far, law, round, patched⟩ := old_finish patches fit out bears last inv (owing g P z n l) fun no I hI => by
    have lt := (List.getElem?_eq_some_iff.1 hI).1
    obtain ⟨C, hC⟩ : ∃ C, (crowds z.w)[no]? = some C := ⟨_, List.getElem?_eq_getElem (by simpa [crowds] using lt)⟩
    obtain ⟨y, hy⟩ : ∃ y, n.moved[no]? = some y := ⟨_, List.getElem?_eq_getElem (lane.recs.1 ▸ lt)⟩
    obtain ⟨rfl, -, -, ⟨I', hI', e⟩, told, -⟩ := lane.neat.roster.one no C hC
    cases hI.symm.trans hI'
    have := owed_loose (g := g) (l := l) (σ := y.secret) lane.neat.roster chain (List.mem_of_getElem? hC)
    rw [e, mat_after, loose_after] at this
    simp only [owing, hC, hy, Option.bind_some, Option.map_some, Option.getD_some]
    exact ⟨this.1, this.2.congr (@Task.after_tries (Bad.of P) G _).symm (count_after _).symm fun k => (told k).symm⟩
  let ω' (k : ℕ) : Coins G := { ω₀ k with round := turn g P j z n who ω k }
  have aims : Aims g P j Sx Sp ω ω' tot z n l who ω₀ (bend P j z n ω) :=
    ⟨⟨fit, out, bears, last, inv, pact⟩, sum, fun _ => rfl, scope, lane, dealt_turn fit out bears lane said fun _ => rfl⟩
  obtain ⟨H', z', n', l', run', sn, right⟩ := run.twin aims rfl first (z' := .init) (n' := { coins := [], moved := [] }) (l' := [])
    ⟨lane_start.1, (old_start (g := g) (Sx := Sx) (ω := ω)).2, ⟨rfl, rfl, fun d i => (if_neg fun h => nomatch h.2).symm⟩, rfl, fun _ _ _ _ => rfl, fun _ _ => id⟩
  have near := right.near
  have marks : z'.s.fast.marks = z.s.fast.marks := by rw [near.fast]
  have meet : now ω' n' = ω₀ := funext fun k => coins_ext (right.lane.drawn.shorn k)
    ((rounds_meet lane right.lane.drawn near.crowds marks near.moved (fun _ => rfl) k).trans (round k).symm)
  have boxed : Boxed g Sx Sp (Shut P z) z.w n' l' := right.lane.boxed.notes near.crowds.symm ⟨rfl, rfl, rfl⟩ (fun _ _ => rfl)
    fun d => by simp only [Shut, State.Marked, near.crowds, marks]
  have extra : n'.extra = owing g P z n l := funext fun no => by
    rw [boxed.extra, near.moved]
    simp only [owing, owed, gain, base, right.lag.bare]
  obtain ⟨τ, l₁, go, quiet, alike⟩ := mend_eq fit out bears lane said scope near.moved (patched z' n' (meet ▸ near) extra) right.fast boxed right.lag
  have far' (k) (le : n.coins.length ≤ k) : ω' k = ω k := coins_ext (by
    rw [aims.same, far k le, now, List.getElem?_eq_none le]; rfl) (turn_far lane le)
  refine ⟨?_, ω', H', z', n', l', τ, l₁, run', sn, near.falls, near.committed, right.fast.keys, go, quiet, alike,
    ⟨z, n, l, Sx, Sp, τ, l₁, go, quiet, lane, fun _ => rfl, far'⟩, far', fun k => ?_⟩
  · let _ := Bad.of z.fallen
    have c := lane.tidy.tidy.count
    rw [lane.drawn.length]
    exact c.2.trans (List.countP_le_length.trans c.1)
  · rw [law_shorn (aims.same k), law, law_shorn (lane.drawn.shorn k)]
end MoulinHelped.Adaptive.More
open MoulinMajority
namespace MoulinHelped.Adaptive
theorem oneMore (patches : Patch.Patches) : OneMore := More.oneMore_of (More.core patches)
end MoulinHelped.Adaptive
