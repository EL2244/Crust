import Graupel.Proof.IdealKeygen.Resharing.Transport
import Graupel.Proof.Resharing.TopLast
import Graupel.Proof.Tamper.Mirrors
import Graupel.Witness.IdealKeygen.Resharing.Game
/-! # Graupel across resharing after the ideal key generation: an honest move, and the abort -/
noncomputable section
namespace Graupel.Reshare.AfterKeygen.Control
open Classical Finset Function Common Common.Threshold
open Graupel.Control (Sure sure_map sure_bind sure_skip sure_all sure_serve_bind sure_leaves sure_call)
open Graupel.Reshare.Control (Conf Plays Shape DoesAt Fair Matched In moving share marked marked_pos seat_old seat_new old_iff new_iff)
open Graupel.Luck.Tie (Only)
open Graupel.Tamper (Change Short)
open Graupel.Tamper.Release (Test)
variable {E : Evaluator} {L : Line} {kem : Kem} {F : Prims E L kem.CT} {C : Finset (Seat L)} {α : Type} {test : Test E}
  {g : (z : Oracles) → z.Ans} {κ : Keys} {P : Seat L → Prop} {γ : Hashed E L}
attribute [local irreducible] rings Short

/-! ## A run of the game with a dealer, beside this one -/
theorem answer_framed {w w' : Conf F} {i r x Q} (log : w'.log = w.log) (same : w'.state i = w.state i)
    (h : Sure g ((model F).answer (.step i r x) w') Q) : Sure g ((model F).answer (.step i r x) w) fun y =>
      ∃ v, Q (y.1, v) ∧ v.log = y.2.log ∧ ∀ j, w'.state j = w.state j → v.state j = y.2.state j := by
  obtain ⟨l, st, ⟨⟩⟩ := w
  obtain ⟨_, st', ⟨⟩⟩ := w'
  cases log
  rw [Model.answer] at h ⊢
  split_ifs at h ⊢
  swap; · exact ⟨_, h, rfl, fun _ => id⟩
  dsimp only at same h ⊢
  rw [same] at h
  refine sure_bind.2 ((sure_bind.1 h).mono fun c u => sure_bind.2 ((sure_bind.1 u).mono fun y v => ⟨_, v, rfl, fun j e => ?_⟩))
  by_cases a : j = i
  · subst a; exact (dif_pos rfl).trans (Eq.symm (dif_pos rfl))
  · exact (dif_neg a).trans (e.trans (Eq.symm (dif_neg a)))
/-- The move is a call of an oracle, or a message to a machine that P marks. -/
def At (P : Seat L → Prop) : Move (scheme F) → Prop | .step i .. => P i | .oracle _ => True | _ => False
/-- The logs agree, and so do the machines that P marks. -/
def Beside (P : Seat L → Prop) (v : Conf (F.naming γ)) (w : Conf F) : Prop := v.log = relog _ w.log ∧ ∀ i, P i → v.state i = w.state i
theorem runs_beside {p : Reshare.Control.Player (F.naming γ) α} {Q v} {w : Books F} (only : Only (At P) p) (h : Plays g p v Q)
    (near : Beside P v w.1) : Runs test g κ p w fun r => ∃ v, Q (r.1, v) ∧ Beside P v r.2.1 := by
  induction p generalizing v w with
  | ret a => exact ⟨v, h, near⟩
  | draw q f ih => exact fun b m => ih b (only b) (h b m) near
  | ask y f ih =>
    rcases y with z | ⟨i, r, y⟩ | i | ⟨_, y⟩
    · exact ih _ (only.2 _) h near
    · have step := answer_framed (w := reconf _ w.1) near.1 (near.2 i only.1) (sure_bind.1 h)
      rw [show (model (F.naming γ)).answer (.step i r y) (reconf _ w.1) = _ from answer_moved F γ (.step i r y) w.1] at step
      exact sure_bind.2 (sure_map.2 ((sure_map.1 step).mono fun z ⟨v', u, log, same⟩ =>
        ih z.1 (only.2 _) u ⟨log, fun j m => same j (near.2 j m)⟩))
    exacts [only.1.elim, y.elim]
theorem only_moving {t S r change} (h : ∀ k, In (Reshare.Control.request F t S r) k → P ((Reshare.Control.request F t S r).seat k)) :
    Only (At P) (moving F t S r change) := by
  have round {x} {M : Number → Prop} (sub : ∀ k, M k → In (Reshare.Control.request F t S r) k) :
      Only (At P) (Reshare.Control.round F (Reshare.Control.request F t S r) x (univ.filter M).toList) := by
    have all : ∀ k ∈ (univ.filter M).toList, M k := by simp
    generalize (univ.filter M).toList = l at all
    induction l with
    | nil => trivial
    | cons k l ih => exact ⟨h k (sub k (all k (.head _))), fun _ => (ih fun j m => all j (.tail _ m)).bind fun _ => trivial⟩
  unfold moving
  iterate 2 refine (round fun _ => id).bind fun _ => ?_
  refine (round fun _ => .inl).bind fun _ => ?_
  iterate 4 refine (round fun _ => .inr).bind fun _ => ?_
  trivial

/-! ## The handles of new sharings -/
theorem answer_exact {w : Conf F} {i run x Q}
    (ok : ¬ w.log.Corrupt i ∧ (model F).allows w.log i run x ∧ (x.isLeft → ∀ t, ¬ w.log.Started i run t))
    (h : DoesAt g run (w.state i) x Q) : Sure g ((model F).answer (.step i run x) w) fun r => ∃ o, Q (o, r.2.state i) ∧
      r.1 = some (o, notes (Core.table (w.state i).1).pk o) ∧ r.2.log = w.log.add (.step i run x o (notes (Core.table (w.state i).1).pk o)) := by
  rw [Model.answer, if_pos ok]
  refine sure_skip fun _ => Sure.bind (Sure.serve (g := fun | .inl z => g z | .inr e => e.elim) (P := fun y => ∃ o s, Q (o, s) ∧
    y = ((o, notes (Core.table (w.state i).1).pk o), s)) (by rintro (_ | e); exacts [rfl, e.elim])
    (Sure.via (g := g) (fun _ => sure_call.2 rfl) (sure_map.2 (Sure.mono h fun y u => ⟨_, _, u, rfl⟩)))) ?_
  rintro ⟨_, _⟩ ⟨⟨o, s, u, rfl⟩, rfl⟩
  exact ⟨o, (congrArg (fun s => Q (o, s)) (dif_pos rfl)).mpr u, rfl, rfl⟩
/-- A share is stored in round 7 alone. -/
theorem stored_listed (c : Core E L) (r) (x : Command (types L kem.EK) ⊕ Input ⊕ Msg kem.CT) : Leaves (fun y => ∀ t, y.1 = .inr (.stored t) →
    ∃ l o d v z u, x = .inr (.inr (.lists l)) ∧ c.runs r = .listed o d v z u) (c.step r x) := by
  unfold Core.step
  dsimp only
  split
  · exact nofun
  · cases c.held; exacts [nofun, Hop.leaves_map _ fun _ => nofun]
  · rename_i q _
    split_ifs; swap; · exact nofun
    cases c.role q; · exact nofun
    refine Proof.Text.leaves_then (P := fun y => ∀ t, y.1 ≠ .stored t) ?_ fun y u t e => (u t (Sum.inr.inj (show Sum.inr y.1 = _ from e))).elim
    unfold greet
    iterate 4 refine Hop.leaves_bind (Hop.leaves_true _) fun _ _ => ?_
    exact nofun
  · rename_i y e
    obtain rfl := Runs.action_msg e
    refine Proof.Text.leaves_then (P := fun z => ∀ t, z.1 = .stored t → ∃ l o d v z u, y = .lists l ∧ c.runs r = .listed o d v z u) ?_
      fun z u t e => let ⟨l, o, d, v, z, u, a, b⟩ := u t (Sum.inr.inj (show Sum.inr z.1 = _ from e)); ⟨l, o, d, v, z, u, a ▸ rfl, b⟩
    unfold advance
    dsimp only
    split
    all_goals repeat' first
      | split_ifs | with_reducible refine Hop.leaves_bind (Hop.leaves_true _) fun _ _ => ?_
      | with_reducible refine Hop.leaves_map _ fun _ => ?_
      | exact fun _ _ => ⟨_, _, _, _, _, _, rfl, ‹_›⟩ | exact nofun
/-- The record of handles holds values of the hash on handles alone, and one of them once a party has noted a key. -/
def Formed (w : Books F) : Prop := (∀ y ∈ w.2.2, ∃ v l, y = F.hash (.inr (.handle v l))) ∧
  ∀ i run pk, w.1.log.Noted i run (.key pk) → w.2.2 ≠ []
theorem Formed.step {w : Books F} (h : Formed w) (i run x) : Sure g (noting F test κ (.step i run x) w) fun r => Formed r.2 := by
  have made (y) : ∀ z ∈ handles F (fun i => (w.1.state i).1) (.step i run x) y ++ w.2.2, ∃ v l, z = F.hash (.inr (.handle v l)) := fun z m => by
    refine (List.mem_append.1 m).elim (fun m => ?_) (h.1 z)
    unfold handles at m
    split at m
    swap; · cases m
    split at m
    exacts [⟨_, _, List.mem_singleton.1 m⟩, nomatch m]
  refine sure_map.2 ?_
  by_cases ok : ¬ w.1.log.Corrupt i ∧ (model F).allows w.1.log i run x ∧ (x.isLeft → ∀ t, ¬ w.1.log.Started i run t)
  swap; · rw [Model.answer, if_neg ok]; exact ⟨made _, fun j r pk n e => h.2 j r pk n (List.append_eq_nil_iff.1 e).2⟩
  refine (answer_exact (Q := fun y => ∀ t, y.1 = .inr (.stored t) → ∃ l o d v z u, x = .inr (.inr (.lists l)) ∧
    (w.1.state i).1.runs run = .listed o d v z u) ok (sure_leaves (Proof.Text.leaves_serve (stored_listed (w.1.state i).1 run x) ..))).mono ?_
  rintro ⟨_, w'⟩ ⟨o, stored, rfl, log⟩
  refine ⟨made _, fun j r pk ⟨_, _, _, ev, note⟩ e => ?_⟩
  rcases List.mem_cons.1 (log ▸ ev :) with same | ev
  swap; · exact h.2 j r pk ⟨_, _, _, ev, note⟩ (List.append_eq_nil_iff.1 e).2
  cases same
  obtain ⟨t, rfl⟩ := Mirror.key_stored note
  obtain ⟨l, _, _, _, _, _, rfl, listed⟩ := stored t rfl
  simp [handles, listed] at e

/-! ## The move -/
variable {S : Finset Party} {r : L.Place} {d : Change} {k : Rings L kem} {a b : Fin (L.t 0 - 1) → RQ}
variable (F r κ) in
/-- The goal of the claim Moves. -/
def Done (w : Conf F) : Prop := (∃ name, ∀ i : Party, i.val < L.n r →
    w.log.Noted (r, i) 0 (.key κ.table.pk) ∧ (Core.held (w.state (r, i)).1).map (·.secrets.handle) = some name) ∧
  (model F).Line w.log true ⟨κ.table.pk, committee 0⟩ ⟨κ.table.pk, committee r⟩ ∧
  ∀ P : Finset Party, L.t r ≤ #P → (∀ i ∈ P, i.val < L.n r) → ∑ i ∈ P, lagrange P i • (share F w (r, i)).getD 0 = ringElement κ.ok
theorem plays_done (h : Fair C S r) (most : #S ≤ 121) (m : Matched k) (short : Reshare.Control.Short κ) :
    Plays g (moving F κ.table S r 0) (Reshare.Control.start F C k κ a) fun y =>
      Shape (κ.table, k.1) C 1792 (· = Reshare.Control.order F κ.table S r) y.2.log ∧ Done F κ r y.2 := by
  refine Sure.mono (Reshare.Control.plays_moving h m 0) ?_
  rintro ⟨_, w⟩ ⟨sh, u, e⟩
  let s : Reshare.Control.Scene F := ⟨k, κ, a, S, r, u⟩
  have fits := h.fits
  have done (i : Party) (v : i.val < L.n r) :
      w.log.Noted (r, i) 0 (.key κ.table.pk) ∧ share F w (r, i) = some (s.total (point i)).1 ∧ (Core.held (w.state (r, i)).1).map
        (·.secrets.handle) = some (s.name (marked (·.val < L.n r) fun j => s.list g (point j) + (0 : Party → Values) j)) := by
    refine (if_pos ⟨(marked_pos v).trans (congrArg some (add_zero _)), ((s.total_low h).lists (h.pos _) _ _).passes
      (fits.2 r).2.1 (fits.2 r).2.2 (fun j x => by rw [marked_pos x]; exact add_zero _) fun l => ?_⟩).mp (e.new i v)
    rw [s.total_zero h]
    exact list_small short (fun l j => by have := (g (.inr (s.rid, marked (·.val < L.n r) s.bytes)) l j).2
                                          simp only [Reshare.Control.Scene.weights, abs_le]; omega) most _ _
  have zero : (0 : Party).val < L.n r := (h.pos r).trans_le (fits.2 r).2.1
  refine ⟨sh, ⟨_, fun i v => ⟨(done i v).1, (done i v).2.2⟩⟩, .next .first ⟨.inr (S, first F κ.table), ?_⟩
    (c' := (r, 0)) (mem_filter.2 ⟨mem_univ _, rfl, zero⟩) ⟨_, rfl, 0, _, seat_new (q := s.q) 0 ▸ e.started _ (.inr (new_iff.2 zero)),
      (done 0 zero).1⟩, fun P big inside => ?_⟩
  · refine h.many.trans (card_le_card_of_injOn (Prod.mk 0) (fun j v => mem_coe.2 (mem_filter.2
      ⟨mem_filter.2 ⟨mem_univ _, rfl, (h.old j v).1⟩, .inl ⟨_, rfl, 0, ?_⟩⟩)) fun _ _ _ _ x => congrArg (·.2) x)
    exact seat_old (q := s.q) j ▸ e.started _ (.inl (old_iff.2 v))
  · refine (sum_congr rfl fun i v => congrArg (lagrange P i • Option.getD · 0) (done i (inside i v)).2.1).trans ?_
    exact (((s.total_low h).map (LinearMap.fst ZQ _ _)) P big 0).trans (congrArg (·.1) (s.total_zero h))
/-- In both forms of the change, the shares of the signers lie on a polynomial of the dealer's form. -/
theorem shares_true (fits : Fits C) (h : ∀ j ∈ S, d.shares j = offsets L b j) :
    ∃ a' : Fin (L.t 0 - 1) → RQ, ∀ j ∈ S, Reshare.Control.shares (d.moved κ) a' j = shares C d κ (Reshare.Control.shares κ a) j := by
  obtain ⟨c, shift, -⟩ := Tamper.Release.shift fits.1 (ringElement κ.ok)
  unfold shares Change.share
  split_ifs
  · exact ⟨b + c, fun j m => (shift b j).trans (congrArg _ (h j m).symm)⟩
  refine ⟨a + b, fun j m => ?_⟩
  rw [h j m, Reshare.Control.shares, Reshare.Control.shares, add_assoc]
  exact congrArg _ ((sum_congr rfl fun k _ => by simp only [Pi.add_apply, Algebra.smul_def, mul_add]).trans sum_add_distrib)
theorem runs_move (h : Fair C S r) (most : #S ≤ 121) (m : Matched k) (short : Short (d.moved κ)) (aligned : ∀ j ∈ S, d.shares j = offsets L b j) :
    Runs test g (d.moved κ) (moving (F.naming (title d.handle (d.moved κ).table)) (d.moved κ).table S r 0)
      (changed F C d κ (Reshare.Control.shares κ a) k, [], []) fun y => (∃ n name, Shape ((d.moved κ).table, k.1) C n
        (· = order (d.moved κ).table ⟨0, name, S, r⟩) y.2.1.log) ∧ Done F (d.moved κ) r y.2.1 ∧ Formed y.2 := by
  obtain ⟨a', same⟩ := shares_true (κ := κ) (a := a) h.fits aligned
  let both : Rings L kem := (k.1, fun s => { k.2 s with
    held := fun j => if s.1 = 0 ∧ (s ∈ C ∨ (0, j) ∈ C) then d.keys (min s.2 j, max s.2 j) else (k.2 s).held j })
  have matched : Matched both := ⟨m.1, fun i j => by simp only [both, true_and, or_comm (a := (0, i) ∈ C), min_comm i j, max_comm i j, m.2 i j]⟩
  have only := only_moving (F := F.naming (title d.handle (d.moved κ).table)) (t := (d.moved κ).table) (change := 0)
    (P := fun s => s ∉ C ∧ (s.1 = 0 → s.2 ∈ S)) fun j n => ⟨h.good ⟨rfl, rfl, rfl⟩ j n, fun e => n.elim (·.2) fun n =>
      (h.later.ne' ((if_neg n.1.not_gt).symm.trans e)).elim⟩
  refine Sure.mono (Sure.and (runs_beside only (plays_done (a := a') h most matched fun z =>
    near_within ((Tamper.Short.low (E := E) 0 0 ∅ (κ := (d.moved κ).below) short).1 z)) ⟨?_, fun s ⟨good, signer⟩ => ?_⟩)
    (Runs.keeps only (I := Formed) (fun y w u v => ?_) ⟨nofun, fun _ _ _ ⟨_, _, _, e, _⟩ => by simp [changed] at e⟩)) ?_
  · exact congrArg (Log.mk _) (Eq.symm (List.map_map (f := Event.corrupt (S := scheme F))))
  · refine Prod.ext ?_ (Prod.ext (congrArg (fun held => ({ k.2 s with held } : Ring kem)) (funext fun j => if_congr ?_ rfl rfl)) rfl)
    · refine Eq.trans ?_ (congrFun (machines_naming ..) s).symm
      unfold Reshare.Control.start cores
      dsimp only
      split_ifs with e
      exacts [by rw [same _ (signer e)]; rfl, rfl]
    · simp [Picked, good]
  · rcases y with z | ⟨i, r, y⟩ | i | ⟨_, y⟩
    exacts [v, v.step i r y, u.elim, y.elim]
  rintro ⟨_, w, l, f⟩ ⟨⟨v, ⟨sh, ⟨name, held⟩, line, sum⟩, log, near⟩, formed⟩
  have new (i : Party) (n : i.val < L.n r) : v.state (r, i) = w.state (r, i) := near _ ⟨h.new i n, fun e => (h.later.ne' e).elim⟩
  dsimp only at log sh held line sum ⊢
  rw [log] at sh held line
  refine ⟨⟨_, _, sh.pub, le_rfl, corrupt_relog _ w.log ▸ sh.corrupt, started_relog _ w.log ▸ sh.started⟩, ⟨⟨name, fun i n =>
    ⟨noted_relog _ w.log ▸ (held i n).1, new i n ▸ (held i n).2⟩⟩, line_relog _ w.log ▸ line, fun P big inside => ?_⟩, formed⟩
  exact (sum_congr rfl fun i n => by unfold share; rw [new i (inside i n)]).trans (sum P big inside)

/-! ## The claims -/
theorem moves : Moves := fun _ _ _ F C _ _ _ fits opened later many old new most c d _ aligned =>
  ends_sure F C c d _ _ (fun _ => Reshare.Control.sure_rings opened) fun _ _ _ _ m short =>
    Runs.acting (Sure.mono (runs_move ⟨fits, later, many, old, new⟩ most m short aligned) fun _ u => ⟨_, _, _, rfl, u.2.1⟩)
theorem wonAfter : WonAfter := fun _ _ _ F C _ _ r fits opened later many old new most c d _ aligned miss test _ =>
  (forge_sure F C test c d _ True (fun _ => Reshare.Control.sure_rings opened) fun _ _ _ _ m opens short => sure_serve_bind.2
    (Runs.acting (Sure.mono (runs_move ⟨fits, later, many, old, new⟩ most m short aligned) fun _ ⟨⟨_, _, sh⟩, _, formed⟩ =>
      sure_forger ⟨_, _, _, rfl, (sure_counts (r := r) sh fits ((card_eq_zero.2 (filter_eq_empty_iff.2 fun j u lt =>
          let ⟨_, e, c⟩ := (mem_filter.1 u).2; new j lt (Fin.ext e ▸ c))).trans_lt (fits.2 r).1)
        (fun _ _ _ e => (Command.reshare.inj e).2.1) opens (.inr nofun)).mono fun _ v =>
          iff_true_intro ⟨fun y u n => let ⟨_, _, e⟩ := formed.1 y n; miss y u _ _ e.symm, v⟩⟩))).trans (if_pos trivial)
theorem aborts : Aborts := fun _ _ _ F C _ _ r fits opened later many old new most c d _ aligned ⟨y, picked, hit⟩ test _ =>
  (forge_sure F C test c d _ False (fun _ => Reshare.Control.sure_rings opened) fun _ _ _ _ m _ short => sure_serve_bind.2
    (Runs.acting (Sure.mono (runs_move ⟨fits, later, many, old, new⟩ most m short aligned) fun _ ⟨_, ⟨⟨_, done⟩, _⟩, formed⟩ =>
      sure_forger ⟨_, _, _, rfl, sure_all _ fun _ => iff_false_intro fun u =>
        let ⟨z, n⟩ := List.exists_mem_of_ne_nil _ (formed.2 _ _ _ (done 0 ((fits.2 r).1.trans_le (fits.2 r).2.1)).1)
        let ⟨_, _, e⟩ := formed.1 z n
        u.1 y picked ((e.trans (hit ..)) ▸ n)⟩))).trans (if_neg id)
end Graupel.Reshare.AfterKeygen.Control
