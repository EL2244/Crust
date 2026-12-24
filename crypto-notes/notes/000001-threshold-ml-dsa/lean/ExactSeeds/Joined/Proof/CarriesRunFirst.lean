import ExactSeeds.Joined.Proof.CarriesRunClerk
import ExactSeeds.Joined.Proof.SignsLeft
/-! # The first run gives what the values fix, and it leaves the kept part free if it closes at its low part -/
noncomputable section
namespace ExactSeeds.Joined.Proof.Carry
open Classical Finset Function Common Setup TheRun
open Shares (Engine)
open Shares.Proof (Trial signedOnly)
open Shares.Proof.Trial (Ran Within Agree likely_run)
open Protocol (Local Hold)
open ExactSeeds.Proof.Runs (Ready begun started agreed)
open scoped ENNReal

namespace Run
section Shares
open Shares Shares.Engine Shares.Proof
variable {Y : Trial} {r : RunReq Y.Γ.N} {st : Y.St} {d m : Y.Mem} {T : Y.Tb}
/-- A coordinator that stops at a refusal runs a first run to its end, but for the chance of a node. -/
theorem likely_view (ready : Ready (E := Y.scene) r 0 st) (w : Within d st.values r) (agree : Agree d m)
    (len : ∀ j ∈ r.O \ Y.C, (m.runs j).length = 0) (idle : ∀ j, (st.party j).runs = []) (fresh : Shares.Proof.Setup.Fresh T 4)
    {K : (Y.G.H → Y.G.Answer Y.ρ) → Y.Drive (Option Sig × List Reply)}
    (hK : ∀ o, (∀ j ∈ r.O \ Y.C, (∃ z, o j = .macs z) ∨ ∃ z, o j = .sent z) → K o = rest Y r 0 d o) :
    mean (lawWith Y.play (Engine.toAll Y.H Y.E Y.C r.O (.start · r) >>= K) ((m, st), T)) (fun y =>
      ind (¬ (Ran r 0 st y.1 y.2.1.2 ∧ Kept r st.values y.2.1.2 ∧ (y.1.2.length = 3 → Shares.Proof.Setup.Fresh y.2.2 4)))) ≤
      Y.risk r st.values := by
  refine le_trans ?_ (likely_run ready w agree len fresh).mean_le
  rw [run_eq, mean_lawWith_seq, mean_lawWith_seq]
  refine mean_mono _ fun y hy => ?_
  obtain ⟨k, o⟩ := starts_kept ready w agree len idle y hy
  rw [hK _ o]
  exact mean_ind_mono _ fun z hz c ran => c ⟨ran.1, kept_play (only_rest _) k z hz, ran.2.2.2⟩
end Shares

theorem free_of {φ : ℕ → ℕ} {k} {y : Hold} (e : onHold φ k y = .free) : y = .free := by cases y <;> first | rfl | cases e

variable {Γ : Profile} {G : Engine Γ} {J : Mat → Setup Γ G} {h : ∀ A, (J A).D.Sound} {H : Bytes → Out} {E : Rho → Mat}
  {C : Finset G.H} {k' : ℕ} {a : Rho × Mat} {s : Pair} {hid known : G.Streams} {points : G.H → G.Wires}
  {x : (J a.2).Session} {rid g : (J a.2).E.Dg} {u u' : Left J h a} {v v' : Right J h a}

theorem only_stepsAt (pk) (n : ℕ) : ∀ left (u : G.Sight) y, Only Shape.Running (stepsAt (J := J a.2) H pk n left u y)
  | 0, _, _ => trivial
  | left + 1, u, y => by
    unfold stepsAt
    split
    · trivial
    · trivial
    · exact Shape.only_bind (Shape.only_toAll _ fun _ => trivial) fun _ => Shape.only_bind
        (Shape.only_closed (ExactSeeds.Proof.challenges_eq (H := H) (hH := fun _ => rfl) ..)) fun _ =>
          Shape.only_bind (Shape.only_call trivial) fun _ => only_stepsAt pk n left ..
theorem only_runAt (pk) (n m r) : Only Shape.Running (runAt (J := J a.2) H pk n m r) := by
  refine Shape.only_bind (Shape.only_toAll _ fun _ => trivial) fun o => ?_
  split_ifs
  · trivial
  · exact Shape.only_bind (Shape.only_call trivial) fun _ => Shape.only_bind (Shape.only_toAll _ fun _ => trivial) fun _ =>
      only_stepsAt ..
  · exact Shape.only_bind (Shape.only_call trivial) fun _ => only_stepsAt ..
theorem runAt_books (pk) (n m r) (st : (J a.2).State) {streams} : Leaves (fun y => ∀ j, (y.2.party j).books = (st.party j).books)
    ((runAt H pk n m r).serve (host H C a s streams) st) :=
  Shape.only_leaves (I := fun st' : (J a.2).State => ∀ j, (st'.party j).books = (st.party j).books)
    (fun _ _ r h => ExactSeeds.Proof.leaves_mono (Shape.books_stay r) fun _ e j => (e j).trans (h j)) (only_runAt pk n m r) fun _ => rfl

/-- The two games after a first run with three replies. -/
theorem between (f : G.Fits C k') (F : x.Fits C 1) (carry : Γ.carry = true) (R : Rel H C s u v) (P : Prepared x u.1)
    (one : One x rid g u.1) (hold : Holding x g u) (good : AllGive 1 u.1) (tie : Tied u.1) (D : Drawn J h H C 2 s x v.2.1.2)
    (Z : Zero x g v.1 v.2.1) (R' : Rel H C s u' v') (same : v'.1 = v.1) (books : ∀ j, (u'.1.party j).books = (u.1.party j).books)
    {o view} (ran : Ran (Y := trial J h H E 2 a s hid known points f) x.request 0 v.2.1.2 (o, view) v'.2.1.2)
    (three : view.length = 3) (fresh : ∀ r g e, 4 < r → v'.2.2.1 (.chain r g e) = none) :
    Between H C s x rid g v.2.1.2.values u' v' := by
  have att : x.request.attempts = [(0, 0)] := by simp [Session.request, length_eq F.lays]
  have zero j : v.1.number j 0 = 0 := (Z.short j).2
  have hon {j} (hj : j ∈ x.O) : j ∈ x.O \ C := mem_sdiff.2 ⟨hj, disjoint_left.1 (apart F.lays) hj⟩
  have off {j} (hj : j ∉ x.O) : v'.2.1.2.party j = v.2.1.2.party j := ran.others j fun c => hj (mem_sdiff.1 c).1
  have closed {j} (hj : j ∈ x.O) := ran.closed three j (hon hj)
  have before j (hj : j ∈ (J a.2).preparers x.y) : (v.2.1.2.party j).hold .kept (0, 0) = .bound (0, 0) ∧
      (v.2.1.2.party j).ready (0, 0) = true ∧ ∀ i < x.y.r.gates, (v.2.1.2.party j).hold .gate (0, i) = .free := by
    obtain ⟨B, hB, o, ho, -⟩ := one.2.1 j hj
    obtain ⟨hd, rdy, -⟩ := (R.party j).minds.within 0 (by simp [hB])
    rw [zero] at hd rdy
    have gave := good j B (by simp [hB]) o ho 0 one_pos
    refine ⟨by rw [hd, tie j B hB o ho gave]; simp [onHold, onName, zero], ?_, fun i hi => ?_⟩
    · rw [rdy]; exact (P.ready j B hB o ho).1 0 (by rw [length_eq F.lays]; exact one_pos) gave
    · rw [hd, (P.ready j B hB o ho).2 i hi]; rfl
  have after j (hj : j ∈ (J a.2).preparers x.y) : (∀ k i, (v'.2.1.2.party j).hold k (0, i) =
      onHold (v.1.number j) k ((u'.1.party j).mind.hold k (0, i))) ∧
      (v'.2.1.2.party j).ready (0, 0) = (u'.1.party j).mind.ready (0, 0) := by
    obtain ⟨B, hB, -⟩ := one.2.1 j hj
    obtain ⟨hd, rdy, -⟩ := (R'.party j).minds.within 0 (by simp [books, hB])
    rw [same, zero] at hd rdy
    exact ⟨hd, rdy 0⟩
  have runs j : (v'.2.1.2.party j).runs = if j ∈ x.O then [⟨x.request, true, view, false⟩] else [] := by
    split_ifs with c
    · rw [closed c, begun]
      split_ifs <;> simp [Local.closeRun, Local.close, agreed, started, (idle R P j).1]
    · rw [off c, (idle R P j).1]
  have runs' j : (u'.1.party j).mind.runs.length = if j ∈ x.O then 1 else 0 := by
    have := congrArg List.length ((R'.party j).minds.runs.symm.trans (runs j))
    rw [List.length_map] at this
    rw [this]; split_ifs <;> rfl
  obtain ⟨sp, pa, eb⟩ := Z.batch
  have none : o = none := ran.out.trans (Shares.Proof.output_none (ran.three.1 three))
  refine ⟨R', ⟨one.1.imp fun _ d => ⟨d.1, fun j => books j ▸ d.2 j⟩, fun j hj => books j ▸ one.2.1 j hj, fun j => books j ▸ one.2.2 j⟩,
    ⟨fun j w hw => ?_, fun j hj => ⟨by rw [runs', if_pos hj], by rw [(R'.party j).usable.sights.1, runs', if_pos hj], fun ap => ?_⟩,
      fun j hj => ?_, fun j hj i hi => free_of (((after j hj).1 .gate i).symm.trans ?_)⟩,
    fun j hj => ?_, fun j hj => ?_, ⟨sp, pa, ran.same.2.1.trans eb⟩, ran.same.1,
    ran.same.2.2.2.2.trans D.rest.1, List.eq_nil_iff_forall_not_mem.2 fun y hy => ?_,
    fun m hm => (ran.settles.only m hm).resolve_left (by rw [D.rest.2.2.1]; exact List.not_mem_nil),
    ran.settles.new (0, 0) (by rw [D.rest.2.1]) (ran.settled rfl _ (by simp [att])), fresh⟩
  · have M := (R'.party j).minds
    have e : onRun (v'.1.number j) w.req = w.req := onRun_zero (by rw [same]; exact zero j) fun y hy =>
      (M.inside.2.2 w hw y hy).trans_le ((R'.party j).books.length_eq.trans_le (by rw [same]; exact (Z.short j).1))
    have : w ∈ (v'.2.1.2.party j).runs := M.runs ▸ List.mem_map.2 ⟨w, hw, by rw [e]⟩
    rw [runs] at this
    split_ifs at this
    · obtain rfl := List.mem_singleton.1 this
      exact ⟨rfl, rfl, three⟩
    · cases this
  · rw [← (R'.party j).minds.tokens, closed hj, begun, if_pos ⟨ap, rfl⟩]
    exact List.mem_cons_self
  · have := P.approves j hj
    rw [← (R.party j).minds.approves] at this
    rw [← (R'.party j).minds.approves, closed (F.sets.2.2.2.1 hj), begun]
    split_ifs <;> exact this
  · by_cases c : j ∈ x.O
    · have mem : (0, i) ∈ x.request.gates := List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩
      rw [closed c, begun]
      split_ifs <;> simp [Local.closeRun, Local.close, agreed, started, (idle R P j).1, mem]
    · rw [off c]; exact (before j hj).2.2 i hi
  · obtain ⟨B, hB, o, ho, -⟩ := one.2.1 j hj
    refine ⟨((R'.party j).minds.above 1 (by simp [books, hB])).2.2, fun c => ?_, ?_⟩
    · have := (R'.party j).usable.waiting 0 B (by simp [books, hB]) c
      rw [this] at ho; cases ho
    split_ifs with c
    · refine free_of (((after j hj).1 .kept 0).symm.trans ?_)
      rw [closed c, begun]
      split_ifs <;> simp [Local.closeRun, Local.close, agreed, started, att, (before j hj).1, carry]
    · refine ⟨((after j hj).2.symm.trans (by rw [off c])).trans (before j hj).2.1, ?_⟩
      have e := ((after j hj).1 .kept 0).symm.trans ((by rw [off c] : _ = _).trans (before j hj).1)
      cases e' : (u'.1.party j).mind.hold .kept (0, 0) with
      | bound y =>
        have lt := (R'.party j).minds.inside.1 _ _ _ e'
        rw [e'] at e
        obtain ⟨b, i⟩ := y
        obtain rfl : b = 0 := by simpa [books, hB] using lt
        obtain rfl : i = 0 := by simpa [onHold, onName, zero] using e
        rfl
      | _ => rw [e'] at e; cases e
  · have e := congrArg (·.holds) R.desks.same.2.2.2.2.2
    have e' := congrArg (·.holds) R'.desks.same.2.2.2.2.2
    rw [same] at e'
    exact (congrFun (congrFun (e'.symm.trans e) _) _).mpr (hold j hj)
  · have := (ran.given y).1 hy
    rw [D.rest.2.2.2, none] at this
    simp at this
end Run

open Run in
theorem runFirst_of (h₁ : Steps) (h₂ : Stays) (RT : ResponseTrue) : RunFirst := by
  intro Γ G J h H E C _ a s hid k' S x z l e F _ carry rid g u v R P tape one hold good tie D
  obtain ⟨c, ⟨m, st⟩, T, ⟨⟩⟩ := v
  have Z := zero S.runs F.lays R P one.2.1 D
  let Y := trial J h H E 2 a s hid (streamsOf g m) m.named S.runs
  let Post (p : Option Sig × List Reply) (z : Y.St) (T' : Y.Tb) : Prop :=
    Ran (Y := Y) x.request 0 st p z ∧ Kept (Y := Y) x.request st.values z ∧ (p.2.length = 3 → Shares.Proof.Setup.Fresh T' 4)
  have couple := coupled_until (fun c u v r b => (h₁ Γ G J h H E C 2 a s hid k' S c u v trivial r b).mono
    (fun _ _ e => e.imp id fun e => ⟨e.1.symm, e.2⟩) le_rfl le_rfl) (h₂ Γ G J h H E C 2 a s hid k' S)
    (x.firstRun H (a, image a.2 s) g) R
  have books := Shape.left_leaves (h := h) (H := H) (C := C) (s := s) (hid := hid) (u := u) (p := x.firstRun H (a, image a.2 s) g)
    (runAt_books (a, image a.2 s) 0 _ x.request u.1)
  refine le_trans (mean_mono _ (g' := fun r => if ∀ j, (r.2.1.party j).books = (u.1.party j).books then _ else 0)
    fun r hr => (if_pos (books r hr)).ge) ?_
  refine (couple _ (fun r => ind (¬ (r.2.1 = c ∧ Post r.1 r.2.2.1.2 r.2.2.2.1))) (fun _ => by split; exacts [ind_le_one _, zero_le_one])
    fun r r' rel => ?_).trans ?_
  · split_ifs with bk
    any_goals exact zero_le
    all_goals
      refine ind_mono fun no yes => ?_
      obtain ⟨e, R'⟩ := rel.resolve_left no.1
      obtain ⟨ec, ran, kept, fresh⟩ := yes
      rw [← e] at ran fresh
      refine no.2 ?_
    · rename_i early
      have three := ran.three.2 early
      exact ⟨three, r'.2, between S.runs F carry R P one hold good tie D Z R' ec bk ran three (fresh three)⟩
    · rename_i late
      exact ⟨fun three => late (ran.three.1 three), result_eq RT S F.takes R' (ec ▸ Z.short) D.rest.2 ran kept⟩
  rw [one_mul, add_zero]
  refine (mean_lawWith_serve (below J h H E C 2 a s hid) (clerk (.plain H E)) _ c ((m, st), T, ())
    fun r => ind (¬ (r.1.2 = c ∧ Post r.1.1 r.2.1.2 r.2.2.1))).symm.le.trans ?_
  have reqs : ∀ i : ℕ, (m.reqs[0]?).bind (·.attempts[i]?) = x.y.r.attempts[i]? := fun i => by rw [reqs_eq R Z]; rfl
  rw [Session.firstRun, serve_runAt (hid := hid) (known := streamsOf g m) (points := m.named) (cap := 2) (d := m) S.runs x.request _
    (apart F.lays) F.sets.2.2.2.1 (by simp only [Engine.Mem.naming, Session.request, List.map_map, comp_def, Z.tag]; rfl) (fun y => ?_)
    fun j hj => ⟨Z.own F.takes hj, onRun_zero (Z.short j).2 fun y hy => (mem_part F.takes hy).1.trans_lt one_pos⟩, mean_lawWith_map,
    mean_below (known := streamsOf g m) (points := m.named) S.runs]
  · simp only [true_and]
    refine (likely_view (Y := Y) (T := T) (r := x.request) (ready S.runs F.takes R P one.2.1 (F.lays.length.symm ▸ good) Z D)
      (within S.runs F.takes R Z D) (agree S.runs R Z)
      (fun j _ => by rw [(idle R P j).2]; rfl) (fun j => (idle R P j).1) (fun _ _ _ _ => by rw [show T = _ from R.tape.trans tape])
      (K := fun o => if ∃ j ∈ x.request.O, Answer.of (J a.2) (o j) = .refused then pure (none, []) else rest Y x.request 0 m o)
      fun o fine => if_neg fun ⟨j, hj, e⟩ => by
        obtain ⟨z, e'⟩ | ⟨z, e'⟩ := fine j (mem_sdiff.2 ⟨hj, disjoint_left.1 (apart F.lays) hj⟩) <;> rw [e'] at e <;> cases e).trans ?_
    unfold Trial.risk Early
    split_ifs
    exacts [le_rfl, le_of_eq (by simp [Session.request, length_eq F.lays]; rfl)]
  · unfold Engine.Mem.first
    congr 1
    funext b
    rcases e : x.request.attempts[b]? with _ | w
    · rfl
    · obtain ⟨i, -, rfl⟩ := List.mem_map.1 (List.mem_of_getElem? e)
      simp only [Option.bind_some, Option.map_some, Z.tag, reqs]; rfl
end ExactSeeds.Joined.Proof.Carry
