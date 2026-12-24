import MoulinMajority.Sealed.Adaptive.Late.Proof.Same
import MoulinMajority.Adaptive.Proof.SplitSteps
/-! # A late name after a fall changes a message and moves a deal -/
noncomputable section
namespace MoulinMajority.Adaptive.Late.Counts
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open MoulinMajority.Adaptive.Apart (plays plays_eq landed dithers)

abbrev four : Setup := ⟨4, 64, 1, 1, 1, 32, fun _ => 0, fun j => j.val + 1, fun _ => 3, fun _ => .c32⟩
theorem four_members : four.members 0 = univ := by decide
theorem four_f (ρ : ℕ) : four.f ρ = 1 := by simp [Setup.f]
theorem four_fit : four.Fit := by
  refine ⟨fun j => ⟨by simp, by have := j.2; simp only at this ⊢; omega⟩, fun ρ => ⟨fun a _ b _ h => Nat.succ_lt_succ h, by simp, ?_⟩⟩
  by_cases h : ρ = 0
  · subst h; exact .inr ⟨le_rfl, by rw [four_members]; decide, rfl⟩
  · exact .inl (filter_eq_empty_iff.2 fun _ _ e => h e.symm)
theorem may_four {z : Stand four} (h : z.falls = []) (j : Party four) : z.May j := by
  have e : z.fallen = ∅ := by rw [Stand.fallen, h]; rfl
  exact ⟨by simp [e], fun ρ => (card_le_card inter_subset_right).trans (by rw [e, four_f]; exact le_rfl)⟩
abbrev tk : Task four := .keygen 0
def r1 : Broadcast four := { nonces := fun _ => .inl 0 }
/-- A shift of the pad of round 3. -/
def shift : PairStreams × PairStreams := (fun v _ => if v = .opening (.ofNat 32 3) then 1 else 0, 0)
def body3 (o : PartyState four) : Vals := o.padded tk 0 3 (Task.plan tk).signs fun n => (Task.plan tk).eval tk 0 o (cell false n) ^ 2
theorem taskOk : tk.Ok :=
  ⟨by simp [Task.parties, Task.committee], by simp only [Task.parties, four_members]; exact univ_nonempty,
    by simp only [Task.parties, four_members]; decide, trivial⟩
theorem dealers : tk.dealers = [0, 1, 2] := by simp only [Task.dealers, Task.parties, four_members, Fin.sort_univ, Task.f, four_f]; rfl
theorem differs {o o' : PartyState four} (r : o'.received = o.received) (s : o'.streams = update o.streams 1 (o.streams 1 + shift)) :
    body3 o' ≠ body3 o := fun e => by
  have p (j) (u) (h : u ≠ .opening (.ofNat 32 3)) : (o'.streams j).1 u = (o.streams j).1 u := by
    rw [s]; by_cases v : j = 1
    · subst v; funext _; simp only [shift, update_self, Prod.fst_add, Pi.add_apply, if_neg h, add_zero]
    · rw [update_of_ne v]
  have p' (j u) : (o'.streams j).2 u = (o.streams j).2 u := by
    rw [s]; by_cases v : j = 1
    · subst v; simp [shift]
    · rw [update_of_ne v]
  have pts : (Task.plan tk).points tk 0 o' false = (Task.plan tk).points tk 0 o false := by
    simp only [Plan.points, PartyState.curve, p _ (.point false) nofun, p', r]
  have ev (n) : (Task.plan tk).eval tk 0 o' (cell false n) = (Task.plan tk).eval tk 0 o (cell false n) := congrArg (fun v : Vals => (v n).1) pts
  have e2 := congrArg (fun v : Vals => (v 0).1) e
  have g : 0 < (Task.plan tk).signs := by decide
  simp only [body3, PartyState.padded, ev, cut, g, if_true, Pi.add_apply, Prod.fst_add, add_right_inj, dealers] at e2
  have u : ([0, 1, 2] : List (Party four)).toFinset = {0, 1, 2} := by decide
  have v : ({0, 1, 2} : Finset (Party four)).erase 0 = {1, 2} := by decide
  have l1 : (0 : Party four) < 1 := by decide
  have l2 : (0 : Party four) < 2 := by decide
  have n1 : (2 : Party four) ≠ 1 := by decide
  rw [s] at e2
  simp [padOver, u, v, shift, nth, l1, l2, n1, n1.symm] at e2
def second : Twin := weight four.point {1, 2} 2 4
/-- The first place of the entry of dealer 0 for party 3 in the kept deal. -/
theorem entry_at (o : PartyState four) : (Task.plan tk).entry tk 0 o true 3 0 =
    second * (o.streams 2).1 (.point true) 0 - (o.streams 1).1 (.point true) 0 + (o.streams 3).1 (.deal true) 0 := by
  have h : tk.holders true = [0, 1, 2, 3] := by simp only [Task.holders, Task.receivers, Task.parties, four_members, Fin.sort_univ, if_true]; rfl
  have g : tk.degree true = 1 := four_f _
  have s : tk.seeded true 0 = [1, 2] := by simp only [Task.seeded, dealers, h, g]; decide
  have u : tk.Unseeded true 0 3 := by simp only [Task.Unseeded, dealers, h, s]; decide
  have w : tk.width = 2 := by simp [Task.width, dealers, Task.f, four_f]
  have c : 0 < Check.ceilDiv ((Task.plan tk).count tk true).1 tk.width ∧ 0 < Check.ceilDiv ((Task.plan tk).count tk true).2 tk.width := by rw [w]; decide
  have t : ([1, 2] : List (Party four)).toFinset = {1, 2} := by decide
  have n : (1 : Party four) ≠ 2 := by decide
  have w₁ : weight four.point {1, 2} 1 4 = -1 := by
    rw [weight, prod_eq_single (2 : Party four) (fun x hx h => by fin_cases x <;> simp_all) fun h => absurd (by simp [n.symm]) h]
    show (((4 : ℕ) : Twin) - (3 : ℕ)) * (((2 : ℕ) : Twin) - (3 : ℕ))⁻¹ = -1
    ext <;> norm_num
  have z (v : Fin (2 ^ 21) → Twin) : nth v 0 = v 0 := by simp [nth]
  have e : o.curve tk 0 true 4 0 = second * (o.streams 2).1 (.point true) 0 - (o.streams 1).1 (.point true) 0 := by
    rw [PartyState.curve, s, t, through, sum_pair n, w₁, ← second]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, z]; ring
  rw [Plan.entry, if_pos u, ← e, ← z ((o.streams 3).1 (.deal true))]
  simp only [cut, c, if_true]; rfl
/-- A name from the deal that was sent and from the streams that the fall showed. -/
def pick (d : Message four) (shown : Shown four) (v : Twin) : PairStreams × PairStreams :=
  (shown.rows.head?.elim 0 (·.2 0)).swap + (fun u _ => if u = .point true then d.deal true 3 0 - v else 0, 0)
/-- A reply to the one run, whose last message has no tags and no entry. -/
theorem replied (g) (z : Stand four) (past o s b lg k) (hw : z.w.runs = [⟨0, ⟨tk, past⟩, o, (s, b) :: lg, some k, none⟩]) (he : s.echo = ∅)
    (hl : s.lists = false) (hs : s.spread = false) (p : Private four) (s' k') (e : k r1 r1.list = .send s' k') : letI := Bad.of z.fallen
    let a := heard ⟨0, ⟨tk, past⟩, o, (s, b) :: lg, some k, none⟩ r1 p o.2
    fixed g (z.answer (.move (.reply 0 r1 p))) =
      (z.w.draw ⟨tk, r1 :: past⟩).bind fun w => pure (.sent (s'.body (w.own a)), { z with w := w.flown 0 a s' k' }) := by
  let _ := Bad.of z.fallen
  have a : z.w.runs[0]? = some ⟨0, ⟨tk, past⟩, o, (s, b) :: lg, some k, none⟩ := by rw [hw]; rfl
  have n : z.names 0 p = p := if_neg (by simp [a, Task.receivers])
  have h : z.w.hears 0 r1 p = some (.inr (.send s' k')) := hears_inr.2 ⟨_, a, take_inr.2 ⟨k, s, b, rfl, rfl, ⟨by simp [hl], by simp [he]⟩, by rw [hs]; exact e.symm⟩,
    fun _ => ⟨rfl, fun j i u => by cases u; rw [hw]; exact Nat.one_pos⟩⟩
  rw [plays_eq]
  simp only [plays, a, n, h, dithers, Draws, Task.attempts, ne_eq, not_true, and_false, if_false]
  congr 1; funext w
  exact PMF.pure_bind ..
/-- The step that deals. -/
def dealing : Outgoing four (PartyState four) := { body := fun o => { deal := fun b => (Task.plan tk).entry tk 0 o b } }
theorem flow : ∃ k, Plan.party tk (Task.plan tk) 0 = .send {} k ∧ ∃ k', (∀ r l, k r l = .send dealing k') ∧
    ∃ s'' k'', k' r1 r1.list = .send s'' k'' ∧ ∀ o, (s''.body o).sum = body3 o := by
  refine ⟨_, rfl, ?_⟩
  have a : ¬ tk.slots ≠ 0 := by simp [Task.slots]
  have b : tk.receivers = ∅ := rfl
  simp only [PartySteps.bind, if_neg a, if_pos b]
  exact ⟨_, fun _ _ => rfl, _, _, rfl, fun o => rfl⟩
theorem old_sane {G : Setup} (fit : G.Fit) {g xs} {z z' : Stand G} (h : Witness.Path g z xs z') (hz : z.Sane) : z'.Sane := by
  induction h with
  | nil => exact hz
  | cons x z r y _ _ m _ ih => exact ih (realHost_sane g x fit (z := (z, ())) hz (r, y, ()) ((PMF.mem_support_map_iff _ _ _).2 ⟨(r, y), m, rfl⟩))
theorem no_twin (g) {d s} (h : d true 3 0 ≠ (Task.plan tk).entry tk 0 ⟨s, 0, 0⟩ true 3 0) : NoTwin g tk 0 d s := fun _ z p a m hi ht hs e => by
  let _ := Bad.of z.fallen
  have ok := old_sane four_fit p Stand.sane_init
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 e
  obtain ⟨c, hc⟩ := List.mem_iff_getElem?.1 m
  obtain ⟨k, e0, k', e1, -⟩ := flow
  have st := congrArg (·[1]?) (ok.tidy.runs c a hc).sent
  simp only [List.getElem?_map, hy, Option.map_some, steps, hi, ht, e0] at st
  have is : y.1 = dealing := by
    rcases q : a.transcript.gots with _ | ⟨r, _ | ⟨r', l⟩⟩ <;> simp only [q, PartySteps.sent, e1] at st
    exacts [absurd st nofun, Option.some.inj st, Option.some.inj st]
  refine h ?_
  rw [ok.seen a m y (List.mem_reverse.1 (List.mem_of_getElem? hy)), is, ← hs]
  exact (entry_at _).trans (entry_at _).symm
theorem counts : NameAfterFallCounts := by
  refine ⟨four, 0, 1, 3, r1, fun _ _ u _ => if u = .deal true then 1 else 0, shift, pick, four_fit, rfl, by decide, fun g T => ?_⟩
  obtain ⟨k, e0, k', e1, s'', k'', e2, body⟩ := flow
  let n' : Private four := ⟨fun _ => none, 0, ∅⟩
  let z₁ : Stand four := { Stand.init with w := (Stand.init : Stand four).w.begun Task.plan 0 tk }
  have w₁ : z₁.w.runs = [⟨0, ⟨tk, []⟩, (n', 0), [({}, {})], some k, none⟩] := by
    simp only [z₁, World.begun, e0]; rfl
  obtain ⟨I, hI⟩ : ∃ I, (⟨tk, [r1]⟩ : Transcript four).sid = some I := ⟨_, rfl⟩
  have task : I.1 = tk := by cases hI; rfl
  let a₁ : PrepRun four := @heard (Bad.of z₁.fallen) four ⟨0, ⟨tk, []⟩, (n', 0), [({}, {})], some k, none⟩ r1 n' 0
  have ea : a₁ = ⟨0, ⟨tk, [r1]⟩, (n', 0), [({}, {})], none, none⟩ := by simp [a₁, heard, n', Task.receives, Task.slots]
  let v₁ : World four := { z₁.w with tables := [(I, T)] }
  let z₀ : Stand four := { z₁ with w := @World.flown (Bad.of z₁.fallen) four v₁ 0 a₁ dealing k' }
  have may : z₀.May 1 := may_four rfl 1
  let b₁ := dealing.body (@World.own (Bad.of z₁.fallen) four v₁ a₁)
  have w₀ : z₀.w.runs = [⟨0, ⟨tk, [r1]⟩, (n', 0), [(dealing, b₁), ({}, {})], some k', none⟩] := by
    simp only [z₀, b₁, World.flown, v₁, w₁, List.set_cons_zero, ea]
  have t₀ : z₀.w.tables = [(I, T)] := rfl
  have f₀ : z₀.fallen = ∅ := rfl
  have tb : (z₀.without 1).w.tables = [(I, T)] := rfl
  have fl : (z₀.without 1).fallen = {1} := rfl
  have sent : b₁.deal true 3 0 = second * T 0 2 (.point true) 0 - T 0 1 (.point true) 0 + T 0 3 (.deal true) 0 := by
    refine (entry_at _).trans ?_
    have f₁ : z₁.fallen = ∅ := rfl
    simp [World.own, ea, hI, v₁, n', f₁]
  let only (s : PairStreams × PairStreams) : Names four := fun l => if l = 1 then some s else none
  have w₂ : (z₀.without 1).w.runs = [⟨0, ⟨tk, [r1]⟩, (⟨only (T 0 1, T 1 0), 0, ∅⟩, 0), [(dealing, b₁), ({}, {})], some k', none⟩] := by
    have n : ¬ (0 : Party four) = 1 := by decide
    simp only [Stand.without, w₀, List.map_cons, List.map_nil, n, if_false, or_false, n']
    congr 4
    funext i
    by_cases u : i = 1
    · subst u; simp [World.own, hI, t₀, f₀, only]
    · simp [u, only]
  have draw (z : Stand four) (h : z.w.tables = [(I, T)]) : z.w.draw ⟨tk, [r1, r1]⟩ = PMF.pure z.w := by
    simp only [World.draw, show (⟨tk, [r1, r1]⟩ : Transcript four).sid = some I from hI, h, List.lookup_cons_self, Option.isSome_some, if_true]
    rfl
  have rows : (z₀.history 1).rows = [(I, fun l => (T 1 l, T l 1))] := by simp [Stand.history, t₀, task, Task.parties, four_members]
  have s₁ : (Response.sent {}, z₁) ∈ (fixed g (Stand.answer (.move (.start 0 tk)) .init)).support := by
    rw [plays_eq, plays, if_pos ⟨taskOk, by simp [Task.parties, four_members, Stand.fallen, Stand.init], by decide, rfl⟩]
    exact (PMF.mem_support_pure_iff ..).2 rfl
  have s₂ : (Response.sent b₁, z₀) ∈ (fixed g (z₁.answer (.move (.reply 0 r1 n')))).support := by
    rw [replied g z₁ _ _ _ _ _ _ w₁ rfl rfl rfl n' dealing k' (e1 ..)]
    refine (PMF.mem_support_bind_iff ..).2 ⟨v₁, ?_, (PMF.mem_support_pure_iff ..).2 rfl⟩
    simp only [World.draw, hI]
    exact (PMF.mem_support_map_iff ..).2 ⟨T, @PMF.mem_support_uniformOfFintype _ instFintypeTable _ T, rfl⟩
  have s₃ : z₀.answer (.fall 1) = pure (some (z₀.history 1), z₀.without 1) := congrArg pure (if_pos may)
  refine ⟨z₁, z₀, b₁, I, z₀.history 1, .cons _ _ (Response.sent {}) z₁ _ _ (by exact s₁) (.nil _), ?_, rfl, rfl, ?_, s₃, rows, fun x => ?_⟩
  · rwa [Stand.answerLate, late_of_early (early_of_none rfl)]
  · rintro rfl; simp [sent]
  · intro y _
    obtain ⟨b₂, w₃, logged⟩ : ∃ b₂, ((z₀.without 1).late y).w.runs = [⟨0, ⟨tk, [r1]⟩, (⟨only x, 0, ∅⟩, 0), [(dealing, b₂), ({}, {})], some k', none⟩] ∧
        b₂.deal true 3 0 = b₁.deal true 3 0 + (T 0 1 (.point true) 0 - x.1 (.point true) 0) := by
      have e : @renamed four (Bad.of (z₀.without 1).fallen) (only (T 0 1, T 1 0)) (fun _ => some x) = only x :=
        funext fun i => by by_cases u : i = 1 <;> simp [renamed, fl, u, only]
      refine ⟨_, by
        simp only [y, Stand.late, World.late, w₂, List.modify_zero_cons, PrepRun.rename]
        rw [if_pos (by simp), e]; rfl, ?_⟩
      have n2 : ¬ (2 : Party four) = 1 := by decide
      have n3 : ¬ (3 : Party four) = 1 := by decide
      simp [dealOn, entry_at, only, n2, n3]; ring
    have s₄ : fixed g ((z₀.without 1).answer y) = _ :=
      (replied g _ _ _ _ _ _ _ w₂ rfl rfl rfl _ s'' k'' e2).trans ((congrArg (PMF.bind · _) (draw _ tb)).trans (PMF.pure_bind ..))
    refine ⟨_, _, _, _, _, _, (replied g _ _ _ _ _ _ _ w₃ rfl rfl rfl _ s'' k'' e2).trans ((congrArg (PMF.bind · _) (draw _ (late_w_tables.trans tb))).trans (PMF.pure_bind ..)),
      by simp only [World.flown, w₃, List.set_cons_zero]; rfl, rfl, rfl, s₄,
      by simp only [World.flown, w₂, List.set_cons_zero]; rfl, rfl, rfl, fun h => ?_, fun e => ?_, fun v e => ?_⟩
    · have one {β : Type} {p : PMF β} {v : β} (e : p = pure v) : v ∈ p.support := e ▸ (PMF.mem_support_pure_iff ..).2 rfl
      refine h _ _ (.cons (.move _) _ _ _ _ _ s₁ (.cons (.move _) _ _ _ _ _ s₂ (.cons (.fall 1) _ _ _ _ _ (one (congrArg (fixed g) s₃))
        (.cons y _ _ _ _ _ (one s₄) (.nil _))))) _ ?_ rfl rfl rfl rfl
      simp only [World.flown, w₂, List.set_cons_zero]; exact List.mem_cons_self
    · rw [body, body]
      refine differs rfl (funext fun i => ?_)
      by_cases u : i = 1
      · subst u; simp [World.own, heard, e, only]
      · simp [World.own, heard, u, fl, only]
    · have at1 : x.1 (.point true) 0 = T 0 1 (.point true) 0 + (b₁.deal true 3 0 - v) := by simp [e, pick, rows]
      refine ⟨⟨b₂.deal, rfl, by rw [logged, at1]; ring⟩, fun ne => no_twin g fun q => ne ?_⟩
      have n2 : ¬ (2 : Party four) = 1 := by decide
      have n3 : ¬ (3 : Party four) = 1 := by decide
      rw [entry_at, sent] at q
      simp [reads, World.own, World.flown, heard, only, n2, n3, Stand.fallen, show z₀.falls = [] from rfl, tb,
        show (⟨tk, [r1, r1]⟩ : Transcript four).sid = some I from hI, at1] at q
      linear_combination -q
theorem committeeFirst : CommitteeFirst := by
  intro G D j z no I hI hn
  unfold Stand.patchAt
  rw [Option.mem_def] at hI
  simp only [hI, Option.bind_eq_bind, Option.bind_some]
  rcases z.2.moved[no]? with _ | y
  · rfl
  simp only [Option.bind_some]
  rcases z.2.coins[y.k]? with _ | ω
  · rfl
  simp only [Option.bind_some]
  rcases e : z.1.w.runs.find? (fun a : PrepRun G => decide (a.transcript.sid = some I.1 ∧ a.result.isSome)) with _ | a
  · rfl
  have p := List.find?_some e
  obtain ⟨r, -, q⟩ := Option.map_eq_some_iff.1 (of_decide_eq_true p).1
  have t : a.transcript.task = I.1.1 := congrArg Prod.fst q
  simp only [Option.bind_some]
  rcases a.result with _ | κ
  · rfl
  simp [guard, t ▸ hn]
end MoulinMajority.Adaptive.Late.Counts
