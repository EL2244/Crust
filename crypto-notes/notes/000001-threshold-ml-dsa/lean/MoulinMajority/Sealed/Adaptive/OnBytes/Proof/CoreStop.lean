import MoulinMajority.Sealed.Adaptive.OnBytes.Proof.CoreStopCore
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Adaptive.Sessions
open MoulinMajority.Sessions (Mac Still Upto put_same calls_none both_ask avg_unif_set fill_all puts_off puts_at puts avg_swap mean_sample mean_bind mean_map on_le_budget mean_ret serve_plain mean_draw serve_bind' serve_nest via_call' lookup_new)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {V α β : Type} {D : Form G V}
variable {w : Both D} {m : ℕ} {i : Party G} {run p : ℕ}

theorem via_mapM {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} (f : α → Prog Q R β) (r : (x : Q) → Prog Q' R' (R x)) (l : List α) :
    (l.mapM f).via r = l.mapM fun a => (f a).via r := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.mapM_cons, Common.via_bind, ih]; rfl
theorem ages_step (L : Log (layered D)) (x y t rid n) : ages (L.add (.step i run x (y, some (t, rid, n)) [])) i rid = n :: ages L i rid := by
  simp [ages, Log.add]
/-- The step End (`Proc.stop`) of an honest party. -/
theorem step_stop (hG : G.Ok) (sd : Sound w.g) (h : w.Inv (m + 1)) (hi : i ∉ G.corrupt) : w.Steps i run (.inr (.give p .stop)) m := by
  by_cases go : ∃ a a', (w.S.desk i).procs p = some a ∧ (w.B.desk i).procs p = some a' ∧ w.ProcOk i a a' ∧ a.live ∧ a.waits ∧
      ¬ ((a.memory.phases 0).isSome ∨ commits a.memory)
  swap
  · refine Both.steps_none h (Nat.le_succ m) hi fun a a' hl hr ok => ?_
    have sh := ok.1.mended (i := i) w.B
    obtain ⟨-, p₂, -, p₄, -, p₆⟩ := sh.public
    have lv : (w.B.mended i a').live = a.live := by rw [sh.1]
    have no (b : Proc G) (l) (e₁ : b.live = a.live) (e₂ : b.waits = a.waits) (e₃ : commits b.memory = commits a.memory)
        (e₄ : (b.memory.phases 0).isSome = (a.memory.phases 0).isSome) : b.take i D l (w.S.desk i).armed .stop = pure none := by
      simp only [Proc.take, Proc.stop, e₁, e₂, e₃, e₄]
      split_ifs with c₁ c₂ c₃
      any_goals rfl
      exact (go ⟨a, a', hl, hr, ok, c₁, c₂, c₃⟩).elim
    exact ⟨[], by rw [no a _ rfl rfl rfl rfl]; rfl, nofun, fun _ => by rw [no _ _ lv p₂ p₄ p₆]; rfl⟩
  obtain ⟨a, a', hl, hr, ok, lv, wt, ea⟩ := go
  obtain ⟨H, at', -, kn, -, ag, st⟩ := (ok.2.2.2 (.inl lv)).resolve_left fun e => by rw [e] at wt; cases wt
  obtain ⟨em, sn, age, -, -, -, -⟩ := st.resolve_right fun ⟨_, _, _, b, _, _, e, _⟩ => ea (.inl (by rw [e]; rfl))
  have sh := ok.1.mended (i := i) w.B
  obtain ⟨a'', ea''⟩ : ∃ a'', a'' = w.B.mended i a' := ⟨_, rfl⟩
  rw [← ea''] at sh
  obtain ⟨p₁, p₂, -, p₄, -, p₆⟩ := sh.public
  have et : a''.t = a.t := by rw [sh.1]
  have er : a''.rid = a.rid := by rw [sh.1]
  have es : a''.sown i = a.sown i := by rw [sh.1]; rfl
  have eage : a''.age = a.age := by rw [sh.1]
  have dp : a.depth ≠ 0 := by
    have := (Sent.stage at'.2.2.1 sn).2.2.2.2.1
    rw [Proc.depth, em, if_pos this]; omega
  let y := disclosed w.g w.K a.t (a.sown i)
  let s₁ := w.s.closed w.g true i .failed a.rid a.t.parties y
  obtain ⟨out, s', L, eq⟩ : ∃ out s', lefts w.g i (a.take i D (mine w.S.recs i) (w.S.desk i).armed .stop) w.s = (some (.sealed out, { a with live := false }), s') ∧
      s'.seen = w.s.seen ∧ (w.s.Agrees .failed a.rid a.t.parties → out = s₁.sealedAt w.g true i .failed a.rid a.t.parties true y ∧ s' = s₁) := by
    have keys := runs_mapM (g := w.g) (guard := true) (ideal := true) (i := i) (s := w.s) (f := fun j => want (.runKey j a.rid))
      (v := fun j => runKey w.g w.K i j a.rid) (partners a.t i) fun j _ => (runs_want ..).trans (does_runKey ..)
    refine ⟨(does w.g true true i (.close .failed a.rid a.t.parties true y) w.s).1, (does w.g true true i (.close .failed a.rid a.t.parties true y) w.s).2, ?_, ?_, fun c => ?_⟩
    · simp only [Proc.take, Proc.stop, lv, wt, not_true, if_false, if_true, if_neg ea]
      refine (runs_bind ..).trans ?_
      rw [show runs (α := Fin 64 → Dig) w.g true true i (want (.seeds a.source a.first)) w.s = (seeds w.g (a.sown i), w.s) from (runs_want ..).trans rfl]
      refine (runs_bind ..).trans ?_
      rw [keys]
      have rc : runs (α := Closed) w.g true true i (want (.close .failed a.rid a.t.parties true y)) w.s =
        does w.g true true i (.close .failed a.rid a.t.parties true y) w.s := runs_want ..
      exact (runs_bind ..).trans (congrArg (fun r : Closed × Mid G => (some (Word.sealed r.1, { a with live := false }), r.2)) rc)
    · rw [does_close]; split
      exacts [rfl, closed_seen _]
    · rw [does_close, if_neg fun u => u.2 c]; exact ⟨rfl, rfl⟩
  refine Both.steps_some h hl hr L fun A bu => ?_
  rw [eq.1] at A
  obtain ⟨rfl, rfl⟩ := eq.2 (h.agrees A at').2
  rw [← ea'']
  have stp : stamp a { a with live := false } = some (a.t, a.rid, a.age) := if_neg dp
  let e : Event (layered D) := .step i run (.inr (.give p .stop)) (.sealed (s₁.sealedAt w.g true i .failed a.rid a.t.parties true y), stamp a { a with live := false }) []
  let b := aged a { a with live := false }; let b' := aged a'' { a'' with live := false }
  have h₀ := (h.mono (Nat.le_succ m)).grow (i := i) (p := p) (run := run) (new := []) (x := .inr (.give p .stop))
    (y := (.sealed (s₁.sealedAt w.g true i .failed a.rid a.t.parties true y), stamp a { a with live := false })) nofun A
  have sh' : Shadow b b' := by
    refine ⟨?_, sh.2⟩
    have d₁ : ({ a'' with live := false } : Proc G).depth ≠ 0 := p₁ ▸ dp
    have d₂ : ({ a with live := false } : Proc G).depth ≠ 0 := dp
    simp only [b, b', aged, if_neg d₁, if_neg d₂]
    rw [sh.1]
  have h₁ := h₀.seat (p := p) (a := b) (a' := b') hi ⟨sh', ok.2.1, ok.2.2.1, fun u => (u.elim nofun fun u => ea (.inr u.2)).elim⟩ fun _ _ _ _ _ _ _ _ _ _ _ => nofun
  rw [Both.seated_grown] at h₁
  have ages' : ages (w.S.log.add e) i a.rid = a.age :: ages w.S.log i a.rid := by simp only [e, stp]; exact ages_step ..
  obtain ⟨g, mg, ln⟩ := Both.good_signer (L := w.S.log) (h.static.log ▸ h.static.bad) (stp ▸ bu)
  have S : Both.Stops ⟨w.g, ⟨w.S.log.add e, w.S.recs, update w.S.desk i (Both.placed (w.S.desk i) p b)⟩, { w.s with seen := [] ++ w.s.seen },
      { w.booked i p b' with log := w.B.log.add e }, w.z, w.u, w.fedX, w.opened⟩ i a'' a.th H := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [et, er, es]
    · exact at'
    · exact kn
    · exact sn
    · exact em ▸ Option.not_isSome_iff_eq_none.1 fun u => ea (.inl u)
    · exact em ▸ fun u => ea (.inr u)
    · intro k lt
      show k ∈ ages (w.S.log.add e) i a.rid
      rw [ages']
      by_cases c : k = a.age
      exacts [c ▸ .head _, .tail _ (ag k (by omega))]
    · intro l v' t' x' H' gv a₁ e₁
      by_contra! lt
      obtain ⟨f, u⟩ := Option.isSome_iff_exists.1 gv
      obtain ⟨t₀, x₀, r, H₀, a₀, -, -, -, -, g₀, -⟩ := h.records.view v' i f hi u
      obtain ⟨rfl, rfl, rfl⟩ := Both.At.same (w := w) A a₀ a₁
      have l' : (ages (w.S.log.add e) i a.rid).Nodup := l
      rw [ages'] at l'
      exact (List.nodup_cons.1 l').1 (e₁ ▸ g₀ a.age (by omega))
    · exact ⟨g, mg, by simpa only [Both.Line, e, stp] using ln⟩
  obtain ⟨B, W, u, r, I⟩ := Both.Stops.stopping hG (by exact sd) h₁ (by exact A) S (w.booked i p b').desk w.B.log
  simp only [et, er, es] at r I
  refine ⟨.sealed ([], [], []), { a'' with live := false }, _, _, _, w.fedX, w.opened, ?_, ?_, r, ?_⟩
  · simp only [Proc.take, Proc.stop, show a''.live = a.live by rw [sh.1], lv, p₂, wt, p₄, p₆, not_true, if_false, if_true, if_neg ea, Common.via_bind, via_mapM]
    refine (rights_then (a := 0) _ rfl).trans ((rights_then _ (rights_mapM (v := fun _ => 0) _ fun _ _ => rfl)).trans rfl)
  · rw [stp, ← et, ← er, ← eage]; exact if_neg (p₁ ▸ dp)
  · exact (congrArg (fun s => Both.Inv ⟨w.g, _, s, _, _, _, w.fedX, w.opened⟩ m) (show s₁ = _ from Both.closed_eta)).mpr I
end MoulinMajority.Adaptive.Sealed.OnBytes.Core
