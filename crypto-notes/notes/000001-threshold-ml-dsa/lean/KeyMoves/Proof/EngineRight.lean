import KeyMoves.Proof.EngineServed
import KeyMoves.Proof.EngineZero

/-! # Under fixed oracles the game on the ideal moves is the front over the systems on messages -/
noncomputable section
namespace KeyMoves.OnEngine
open Common Common.KeyOnly Finset Function Classical
open MoulinTables (KeyTest)
open MoulinCores (coupled_seq)
namespace Plan
variable {T : Sorts} {D : Design T} {C : Picks T} {g : ℕ} {π : Plan D g} {k most : ℕ} {ε : ℝ} (o : (z : π.Z) → π.ZV z) (Q : ℕ) (key : KeyOnly.Key) (H : Bytes → Out)
  {N N' : π.Names}
def Match (N : π.Names) (s : π.Left) (r : Base D g × π.Mails) : Prop := s.2 = r.1 ∧ ∀ w,
  (w ∈ s.2.2 → ServedAt o key N s.2.1.1 w (s.1 w) (r.2 w)) ∧ (w ∉ s.2.2 → Fresh key w (s.1 w) (r.2 w))
variable (C) in
def hostL (c : π.Call) (s : π.Left) := fixed o (π.left C Q key H π.laid c s)
variable (C) in
def hostR (c : π.Call) (r : Base D g × π.Mails) : PMF (Call.Reply π c × Base D g × π.Mails) :=
  (fixed o ((π.frontAt C key H c r.1).serve (π.mails Q key H) r.2)).map fun a => (a.1.1, a.1.2, a.2)
theorem left_eq (c : π.Call) (s : π.Left) : hostL C o Q key H c s = (lawWith (lowAt C o H s.2.1.1 (Call.next π s.2.2 c)) (π.honest Q key c s.1) s.2.1).map
    fun r => (r.1.1, r.1.2, r.2, Call.next π s.2.2 c) := by rw [hostL, left, fixed_map, fixed_serve']; rfl
theorem fixed_mid (x) (s : Moves T) (m : π.Mails) : fixed o (((keyed (ideal D C) x s).via π.midPos).serve (π.mails Q key H) m) =
    .pure (outcome x s (val (tab o) (idealStep D C (x.handed s.2) x s.1)), m) := by
  rw [serve_via, show (fun y m => (π.midPos y).serve (π.mails Q key H) m) = fun y m => (·, m) <$> π.atPos y from funext₂ fun _ _ => serve_call .., serve_still,
    fixed_map, fixed_act o (t := tab o) fun _ => rfl, PMF.pure_map]
theorem fixed_read {z w a} {m : π.Mails} (sv : ServedAt o key N z w a (m w)) (rid) :
    fixed o ((π.sys w (.read rid)).serve (π.mails Q key H) m) = .pure (some fun U => (inner o w).2 (rid, U), m) := by
  have op : (m w).1.fixed ∧ (m w).1.desk.book.key ≠ none := by
    obtain ⟨op, V, kn, d, -⟩ := sv
    rw [show (m w).1 = _ from d.1]; exact op
  rw [fixed_sys, fixed_mail]
  simp only [Team.host, MoulinTables.Run.Frame.turn, if_pos op, lawWith_pure, PMF.pure_map]
  exact congrArg (fun y => PMF.pure (_, y)) ((congrArg (fun e => update m w ((m w).1, e)) sv.hid).trans (update_eq_self ..))
variable (hH : Injective D.H) (hC : C.Ok D) (ok : π.Ok C k most ε)
include hH hC ok
theorem act_match {x held s m} (a : π.Allowed C (π.forms.of key.2) N s (.inl (.inr x))) (M : Match o key N (held, s) (s, m)) :
    Coupled (fun r r' => r.1 = r'.1 ∧ r.2.1 = held ∧ r'.2 = (r.2.2, m)) 1 0 (hostL C o Q key H (.inl (.inr x)) (held, s)) (hostR C o Q key H (.inl (.inr x)) (s, m)) := by
  obtain ⟨⟨z, κ⟩, S⟩ := s
  rw [left_eq, honest, lawWith_map, pass, lawWith_call, lowAt, low, fixed_act o (fixed_laid o), PMF.pure_map, PMF.pure_map, hostR, frontAt, serve_seq, fixed_bind,
    fixed_mid, PMF.pure_bind]
  simp only [Call.next]
  by_cases lk : ∃ kk y, x = .look kk y
  swap
  · have e : val (seen o z S) (idealStep D C (x.handed κ) x z) = val (tab o) (idealStep D C (x.handed κ) x z) := by
      unfold val
      rw [Only.tabVal (ideal_within hH a.1.1)]
      rintro y (⟨v, e, d⟩ | d)
      · exact seen_inner o hH ok e fun c _ b => by rw [number_signer d] at b; cases b
      cases x <;> try exact d.elim
      · exact (lk ⟨_, _, rfl⟩).elim
      · rename_i use
        refine seen_inner o hH ok d fun c dc b => ?_
        cases use <;> try cases b
        obtain ⟨w, U, e⟩ := a.2
        cases ok.labels (a₁ := c) (a₂ := ⟨w, .probe U⟩) e
        exact dc
      · exact a.2.elim
    rw [dif_neg fun ⟨_, _, _, e, _⟩ => lk ⟨_, _, e⟩, e, serve_pure, fixed_pure, PMF.pure_map]
    exact .pure ⟨rfl, rfl, rfl⟩
  obtain ⟨kk, y, rfl⟩ := lk
  have ev : (∀ t, val t (idealStep D C κ (.look kk y) z) = none) ∨ ∀ t, val t (idealStep D C κ (.look kk y) z) = some ([t (some kk, D.H y)], z) := by
    simp only [idealStep, step, val_map, val_bind, val_guard, val_read, val_pure]
    split_ifs
    exacts [.inr fun _ => rfl, .inl fun _ => rfl]
  rcases ev with ev | ev
  · simp only [Act.handed, ev, outcome, Option.elim, Option.isSome_none, Bool.false_eq_true, false_and, exists_false, dite_false, serve_pure, fixed_pure, PMF.pure_map]
    exact .pure ⟨rfl, rfl, rfl⟩
  split_ifs with h
  · obtain ⟨-, k', e₁, e₂⟩ := h.choose_spec
    generalize h.choose = c at e₁ e₂ ⊢
    clear h
    obtain ⟨w, rid, U⟩ := c
    cases e₁
    simp only [Act.handed, ev, outcome, Option.elim] at e₂ ⊢
    have hw : w ∈ S := by_contra fun n => a.2 w n rid U rfl
    have sv := (M.2 w).1 hw
    have ne : U ≠ (π.at' w).C' := by
      rintro rfl
      have : w.1.K.bad D ∩ w.1.L ⊆ (π.at' w).lines (π.at' w).C' := inter_subset_left.trans ((ok.teams w).2.2.2.2.2.2.2.2 ▸ (hC.plus _ w.2.1).1)
      simp [cell, Team.Mark.key, this] at e₂
    have ce : (some kk, D.H (π.word w (.round rid U))) = π.cell z w (.round rid U) := Prod.ext e₂.symm rfl
    rw [serve_map, fixed_map, fixed_read o Q key H (m := m) sv, ce, seen_drawn o hH ok hw (show π.Drawn w (.round rid U) from trivial)]
    simp only [PMF.pure_map, Option.getD_some, inner, Team.turned, if_neg ne]
    exact .pure ⟨rfl, rfl, rfl⟩
  · simp only [Act.handed, ev, outcome, Option.elim] at h ⊢
    rw [seen_other o fun c hc dc e => h ?_]
    · rw [serve_pure, fixed_pure, PMF.pure_map]; exact .pure ⟨rfl, rfl, rfl⟩
    obtain ⟨w, mk⟩ := c
    by_cases r : ∀ rid U, mk ≠ .round rid U
    · cases (congrArg Prod.fst e).trans (ok.cell_none hC dc r z)
    simp only [not_forall, not_not] at r
    obtain ⟨rid, U, rfl⟩ := r
    exact ⟨⟨w, rid, U⟩, rfl, kk, by rw [hH (congrArg Prod.snd e)], (congrArg Prod.fst e).symm⟩
omit hC in
theorem order_match (kt : KeyTest key.2) {w x y held s m} (a : π.Allowed C (π.forms.of key.2) N s (.inr ⟨⟨w, x⟩, y⟩)) (M : Match o key N (held, s) (s, m)) :
    Coupled (fun r r' => r.1 = r'.1 ∧ Match o key N r.2 r'.2) 1 0 (hostL C o Q key H (.inr ⟨⟨w, x⟩, y⟩) (held, s)) (hostR C o Q key H (.inr ⟨⟨w, x⟩, y⟩) (s, m)) := by
  obtain ⟨⟨z, κ⟩, S⟩ := s
  have hx : (π.at' w).By (y.map (·.1)) x := by
    cases y with
    | none => exact a.2.elim (fun e => .inl ⟨rfl, .inl e⟩) fun e => e.elim (fun e => .inl ⟨rfl, .inr e⟩) fun e => .inr e.2
    | some b => exact .inr a.2.1
  have ld (b) (hb : b ∈ y) : π.Loads (π.forms.of key.2) N z w b := by cases hb; exact a.2.2
  have go {m' : π.Mails} (hw : w ∈ Call.next π S (.inr ⟨⟨w, x⟩, y⟩)) (sv : ServedAt o key N z w (held w) (m' w)) (e : ∀ v ≠ w, m' v = m v) :
      Coupled (fun r r' => r.1 = r'.1 ∧ Match o key N r.2 r'.2) 1 0 (hostL C o Q key H (.inr ⟨⟨w, x⟩, y⟩) (held, (z, κ), S))
        ((fixed o (((·, (z, κ), Call.next π S (.inr ⟨⟨w, x⟩, y⟩)) <$> π.sys w x).serve (π.mails Q key H) m')).map fun a => (a.1.1, a.1.2, a.2)) := by
    rw [left_eq, honest, lawWith_map, PMF.map_comp, serve_map, fixed_map, PMF.map_comp]
    refine Coupled.map ((move_served o Q key H hH ok a.1.1 hw y hx ld sv κ).mono ?_ le_rfl le_rfl)
    rintro ⟨⟨r, h'⟩, _⟩ ⟨_, _⟩ ⟨rfl, rfl, b, rfl, sb⟩
    refine ⟨rfl, rfl, fun v => ?_⟩
    by_cases c : v = w
    · subst c
      simp only [comp_apply, update_self]
      exact ⟨fun _ => sb, fun n => (n hw).elim⟩
    · have : v ∈ Call.next π S (.inr ⟨⟨w, x⟩, y⟩) ↔ v ∈ S := by cases y <;> simp [Call.next, c]
      simp only [comp_apply, update_of_ne c, this, e v c]
      exact M.2 v
  rw [hostR]
  simp only [frontAt]
  split_ifs with hw
  · exact go (by cases y <;> simp [Call.next, hw]) ((M.2 w).1 hw) fun _ _ => rfl
  have fr := (M.2 w).2 hw
  cases y with
  | some b =>
    obtain ⟨e, f, sv⟩ := fixed_opening o Q key H kt (ld b rfl) (s := m) ⟨rfl, fr.2⟩ ok
    rw [Option.elim_some, serve_seq, fixed_bind, f, PMF.pure_bind]
    exact go (m' := update m w e) (.inl rfl) (by rw [update_self, show held w = _ from fr.1]; exact sv) fun v c => update_of_ne c ..
  | none =>
    obtain ⟨e₁, h₀, e₂⟩ := fr
    have fin (v) : (v ∈ S → ServedAt o key N z v (update held w (held w) v) (update m w ({}, .first (inner o w).1.table) v)) ∧
        (v ∉ S → Fresh key v (update held w (held w) v) (update m w ({}, .first (inner o w).1.table) v)) := by
      by_cases c : v = w
      · subst c; simp only [update_self]; exact ⟨fun n => (hw n).elim, fun _ => ⟨e₁, _, rfl⟩⟩
      · simp only [update_of_ne c]; exact M.2 v
    rw [Option.elim_none, pure_bind, left_eq, honest, lawWith_map, law_move o Q key H hH ok a.1.1 none hx nofun, serve_map, fixed_map, fixed_sys, fixed_mail,
      show m w = _ from e₂]
    rcases a.2 with ⟨q, rfl⟩ | ⟨q, rfl⟩ | ⟨c, -⟩
    · simp only [Team.host, MoulinTables.Run.Frame.turn, lawWith_map, MoulinTables.Wire.look, lawWith_call, Team.under', PMF.pure_map]
      exact .pure ⟨rfl, rfl, fin⟩
    · simp only [Team.host, MoulinTables.Run.Frame.turn, lawWith_map, MoulinTables.Run.Frame.port, MoulinTables.Run.Frame.mailPorts, via_call, lawWith_call]
      erw [PMF.pure_map, PMF.pure_map, PMF.pure_map, PMF.pure_map, PMF.pure_map, PMF.pure_map, PMF.pure_map, PMF.pure_map, PMF.pure_map]
      exact .pure ⟨rfl, rfl, fin⟩
    · exact (hw c).elim
omit hC in
theorem Match.next {held m} {s s' : Base D g} (M : Match o key N (held, s) (s, m)) (gd : π.Good C N s) (n : Next D C s.1.1 s'.1.1) (e : s'.2 = s.2) (st : Stands N N') :
    Match o key N' (held, s') (s', m) := ⟨rfl, fun w => ⟨fun hw => ((M.2 w).1 (e ▸ hw)).next o key hH ok gd.1 (gd.2 w (e ▸ hw)) n st, fun hw => (M.2 w).2 (e ▸ hw)⟩⟩
end Plan

theorem laidRight : LaidRight := fun T D C g π Q key H A k most ε o hH hC ok kt => by
  have c := Plan.gates_coupled (v := π.forms.of key.2) (h := Plan.hostL C o Q key H) (h' := Plan.hostR C o Q key H) (·.2) (Plan.Match o key) ?_ hH ok Q key.pub ?_ A
    (gs := {}) (s := (π.first key.pub, (({}, {}), 0), ∅)) (t := (((({}, {}), 0), ∅), fun w => (π.at' w).firstMail)) .first
    ⟨rfl, fun w => ⟨nofun, fun _ => ⟨rfl, _, rfl⟩⟩⟩
  · rw [Plan.onLeft, Plan.onRight, ← Plan.frontedBy_eq (π.forms.of key.2) A, Plan.frontedBy, serve_map, Functor.map_map]
    generalize A.serve (π.gates Q (π.forms.of key.2) key.pub) {} = B at c ⊢
    rw [serve_serve_pair, Functor.map_map, fixed_map, fixed_map, fixed_serve', fixed_serve', ← mean_ind_true, ← mean_ind_true, mean_map, mean_map]
    have := c (fun r => ind (Plan.win key H r.1.1 fun w => (r.2.1 w).1.desk.book.signed)) (fun r => ind (Plan.win key H r.1.1 fun w => (r.2.2 w).1.desk.book.signed))
      (fun _ => ind_le_one _) fun r r' ⟨e, N, M⟩ => by
        have : (fun w => (r.2.1 w).1.desk.book.signed) = fun w => (r'.2.2 w).1.desk.book.signed := funext fun w => by
          by_cases hw : w ∈ r.2.2.2
          · obtain ⟨-, V, kn, d, -⟩ := (M.2 w).1 hw; rw [show (r'.2.2 w).1 = _ from d.1]; rfl
          · obtain ⟨a, _, b⟩ := (M.2 w).2 hw; rw [a, b]; rfl
        rw [this, e]
    rw [one_mul, add_zero] at this
    refine this.trans_eq ?_
    congr 2
    funext c s
    rw [Plan.hostR, fixed_map]
  · rintro N c ⟨held, s⟩ ⟨_, m⟩ a M
    obtain rfl : s = _ := M.1
    have af := fixed_leaves o (Plan.left_after Q key H hH ok π.laid c (s := (held, s)) a.1.1)
    rcases c with (z | x) | ⟨⟨w, x⟩, y⟩
    · show Coupled _ _ _ (PMF.pure _) (PMF.map _ (PMF.pure _))
      rw [PMF.pure_map]; exact .pure ⟨rfl, rfl, M⟩
    · refine (Mail.coupled_support (Plan.act_match o Q key H hH hC ok a M) af).mono ?_ le_rfl le_rfl
      rintro ⟨r, _, s'⟩ ⟨_, _⟩ ⟨⟨rfl, rfl, rfl⟩, e⟩
      exact ⟨rfl, e, M.next o key hH ok a.1 (e.1.next hH a.1.1) e.2 fun _ _ e => e⟩
    · exact (Mail.coupled_support (Plan.order_match o Q key H hH ok kt a M) af).mono (fun _ _ e => ⟨e.1.1, e.2, e.1.2⟩) le_rfl le_rfl
  · rintro N N' ⟨held, s⟩ ⟨_, m⟩ gd st M
    obtain rfl : s = _ := M.1
    exact M.next o key hH ok gd (.refl gd.1) rfl st

end KeyMoves.OnEngine
