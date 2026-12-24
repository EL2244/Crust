import Gyre.Keyed.Quantum.Proof.SplitDraw
import Gyre.Keyed.Proof.SplitHost
/-! # Nonces and keys may be drawn at the start -/
noncomputable section
namespace Gyre.Keyed.Typed.Lifted
open Common Gyre.Circuit Gyre.Engine Classical Function Prog Finset
open scoped ENNReal
variable {p : Setup} {π : Primitives} {α β : Type}
variable (z : Seeds p.N π) (enc : Use × Digest → Bytes) (mat : Rho → Vec 6 Fq → List Fq) (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat)

def moveC (key : Address p → Code p π (Pair p)) (mv : Move p π) (s : State p π) : Code p π (Sent p π × State p π) :=
  match mv, s.record, s.procs[mv.proc]? with
  | .deal n M a o, some c, some x => checkList enc c x M a o >>= fun r => r.elim (pure ({}, s)) fun sid =>
      key (sid, x.party) >>= fun k => (fun y => (y.1, { s with procs := s.procs.set n y.2 })) <$> dealRest enc x M o sid k
  | mv, _, _ => drive enc mat Γ H E z.public mv s
theorem moveC_deal {key n M a o c x} {s : State p π} (hr : s.record = some c) (hx : s.procs[n]? = some x) :
    moveC z enc mat Γ H E key (.deal n M a o) s = checkList enc c x M a o >>= fun r => r.elim (pure ({}, s)) fun sid =>
      key (sid, x.party) >>= fun k => (fun y => (y.1, { s with procs := s.procs.set n y.2 })) <$> dealRest enc x M o sid k := by
  simp only [moveC, Move.proc, hr, hx]
theorem moveC_other {key mv} {s : State p π} (hd : ∀ n M a o, mv = .deal n M a o → s.record = none ∨ s.procs[n]? = none) :
    moveC z enc mat Γ H E key mv s = drive enc mat Γ H E z.public mv s := by
  unfold moveC
  split
  · rename_i hr hx
    rcases hd _ _ _ _ rfl with h | h
    exacts [by simp [h] at hr, by simp [Move.proc, h] at hx]
  · rfl
theorem moveG_eq {X : Type} {Y : X → Type} (rd non) (key : State p π → Address p → Prog X Y (Pair p)) (keyC : Address p → Code p π (Pair p)) (mv) (u : Real p π)
    (hk : ∀ a t, (keyC a).serve (hand z rd non) t = (·, t) <$> key u.1 a) : moveG z enc mat Γ H E rd non key mv u =
      (fun y => (y.1.1, y.1.2, y.2)) <$> (moveC z enc mat Γ H E keyC mv u.1).serve (hand z rd non) u.2 := by
  rcases deal_cases mv u.1 with ⟨n, M, a, o, c, x, rfl, hr, hx⟩ | hd
  · rw [moveG_deal _ _ _ _ _ _ _ _ _ hr hx, moveC_deal _ _ _ _ _ _ hr hx, serve_seq, _root_.map_bind]
    congr 1; funext r
    cases r.1 with
    | none => rfl
    | some sid => simp only [Option.elim, serve_seq, hk, bind_map_left, _root_.map_bind, serve_map, Functor.map_map]
  · rw [moveG_other _ _ _ _ _ _ _ _ _ hd, moveC_other _ _ _ _ _ _ hd]
theorem calm_check (c : Record p π) (x M a o) : Calm (fun r => r.isSome → x.batch = none) (checkList enc c x M a o) := by
  refine (Calm.vetted ..).bind fun _ => ?_
  split
  · exact .pure (by simp)
  · rename_i h
    exact (Calm.hash _).bind fun _ => (Calm.each fun _ => by exact Calm.use _).bind fun _ => .pure fun _ => (not_not.1 h).1
theorem calm_rest (x : Proc p π) (M o sid k) : Calm (fun y => y.2.party = x.party ∧ y.2.batch.map (·.sid) = some sid) (dealRest enc x M o sid k) := by
  refine Calm.bind (Calm.each fun _ => by split; exacts [.pure trivial, .use _]) fun _ => ?_
  refine Calm.bind (Calm.each fun l => Calm.ask (.kappa (k.1 l) sid x.party l)) fun _ => ?_
  refine Calm.bind (Calm.each fun l => (Calm.ask (.stream (k.1 l) sid x.party l)).map fun _ => trivial) fun _ => ?_
  refine Calm.bind (Calm.each fun l => Calm.elim _ trivial fun _ => Calm.map ?_ fun _ => trivial) fun _ => ?_
  · exact (Calm.ask _).map fun _ => trivial
  exact (Calm.mapM (fun _ => Calm.hash _) _).bind fun _ => (Calm.gamma ..).bind fun _ => (Calm.signOn ..).bind fun _ => .pure ⟨rfl, rfl⟩
/-- The addresses at which a process has dealt. -/
def Used (s : State p π) : Set (Address p) := {a | ∃ x, Dealer s a.1 a.2 x}
def Steady (s t : State p π) : Prop := t.procs.length = s.procs.length ∧ Used s ⊆ Used t
theorem Framed.steady {s t : State p π} (h : Framed s t) : Steady s t := ⟨h.1, fun a ⟨x, hx, e₁, e₂⟩ => by
  obtain ⟨n, hn⟩ := List.getElem?_of_mem hx
  obtain ⟨y, hy, a₁, a₂⟩ := h.2 n x hn
  exact ⟨y, List.mem_of_getElem? hy, a₁.trans e₁, a₂ ▸ e₂⟩⟩
theorem steady_set {s : State p π} {n x y} (hx : s.procs[n]? = some x) (hb : x.batch = none) : Steady s { s with procs := s.procs.set n y } :=
  ⟨List.length_set, fun a ⟨w, hw, e₁, e₂⟩ => by
    obtain ⟨k, hk⟩ := List.getElem?_of_mem hw
    have : n ≠ k := by rintro rfl; rw [hx] at hk; cases hk; simp [hb] at e₂
    exact ⟨w, List.mem_of_getElem? (i := k) (by simpa [List.getElem?_set_ne this] using hk), e₁, e₂⟩⟩
theorem Fresh.mono {n} {P P' Q Q' : α → Prop} {c : Code p π α} (h : Fresh n P P' c) (a : ∀ x, P x → Q x) (b : ∀ x, P' x → Q' x) : Fresh n Q Q' c := by
  induction c with
  | ret x => exact b x h
  | draw l k ih => exact fun v => ih v (h v)
  | ask x k ih =>
    rcases x with x | x
    · exact fun v => ih v (h v)
    · cases x <;> first | exact fun v => ih v (h v) | exact ⟨h.1, h.2.1, fun v => ⟨(h.2.2 v).1, leaves_mono a (h.2.2 v).2⟩⟩
theorem Calm.bind' {P : β → Prop} {Q : α → Prop} {c : Code p π β} {f : β → Code p π α} (h : Calm P c) (hf : ∀ a, P a → Calm Q (f a)) : Calm Q (c >>= f) := by
  induction c with
  | ret a => exact hf a h.2
  | draw l k ih => exact ⟨fun b => (ih b ⟨h.1 b, h.2 b⟩).1, fun b => (ih b ⟨h.1 b, h.2 b⟩).2⟩
  | ask x k ih =>
    have e : (isNonce x).toNat = 0 := Nat.le_zero.1 h.1.1
    have : ∀ v, Calm P (k v) := fun v => ⟨by simpa [e] using h.1.2 v, h.2 v⟩
    exact ⟨⟨h.1.1, fun v => by rw [e]; exact (ih v (this v)).1⟩, fun v => (ih v (this v)).2⟩
theorem fresh_move {key : Address p → Code p π (Pair p)} (hk : ∀ a, Calm (fun _ => True) (key a)) (mv s) : Fresh s.procs.length
    (fun y => y.2.procs.length = s.procs.length + 1 ∧ Used s ⊆ Used y.2) (fun y => Steady s y.2) (moveC z enc mat Γ H E key mv s) := by
  rcases deal_cases mv s with ⟨n, M, a, o, c, x, rfl, hr, hx⟩ | hd
  · rw [moveC_deal _ _ _ _ _ _ hr hx]
    refine Calm.fresh ((calm_check ..).bind' fun r hr => ?_)
    cases r with
    | none => exact .pure ⟨rfl, subset_rfl⟩
    | some sid => exact (hk _).bind fun k => (calm_rest ..).map' fun _ _ => steady_set hx (hr rfl)
  · rw [moveC_other _ _ _ _ _ _ hd]
    refine (fresh_drive enc mat Γ H E _ mv s hd).mono ?_ fun _ h => h.steady
    rintro y ⟨x, e, -⟩
    exact ⟨by simp [e], fun a ⟨w, hw, b⟩ => ⟨w, by simp [e, hw], b⟩⟩

/-! ## One call of honest code -/
abbrev Src (p : Setup) (π : Primitives) := ℕ → Party p → Digest → π.kem.EK → Prog (In p π) In.Out Digest
abbrev Low (p : Setup) (π : Primitives) := (Book p.N π × Log p π) × Tab (In.Out (p := p) (π := π))
def step₁ (non : Src p π) := under (ro In.law) (hand z call non)
def tabled : Src p π := fun n i t e => call (In.nonce n i t e)
def sampled : Src p π := fun _ _ _ _ => sample (unif _)
def given (ν : Fin p.procs → Digest) : Src p π := fun n _ _ _ => pure (nth ν n)
def erase (T : Tab (In.Out (p := p) (π := π))) : Tab (In.Out (p := p) (π := π)) | .nonce .. => none | x => T x
theorem step₁_calm (non non' : Src p π) {x} (h : isNonce x = false) : step₁ z non x = step₁ z non' x := by
  rcases x with x | x
  · rfl
  · cases x <;> first | rfl | cases h
theorem ro_erase {x : In p π} (h : isNonce (.inr x) = false) (T) : (ro In.law x T).map (fun r => (r.1, erase r.2)) = ro In.law x (erase T) := by
  have e : erase T x = T x := by cases x <;> first | rfl | cases h
  have u (v) : erase (update T x (some v)) = update (erase T) x (some v) := by
    funext y
    by_cases hy : y = x
    · subst hy; cases y <;> first | (cases h; done) | simp [erase]
    · cases y <;> simp [erase, hy]
  rcases hT : T x with _ | v
  · rw [ro_none _ hT, ro_none _ (e.trans hT), PMF.map_comp]; exact congrArg (PMF.map · _) (funext fun v => congrArg _ (u v))
  · rw [ro_some _ hT, ro_some _ (e.trans hT), PMF.pure_map]
theorem step₁_erase (non : Src p π) {x} (h : isNonce x = false) (u : Low p π) :
    (step₁ z non x u).map (fun r => (r.1, r.2.1, erase r.2.2)) = step₁ z non x (u.1, erase u.2) ∧
    ∀ r ∈ (step₁ z non x u).support, ∀ n i t e, r.2.2 (.nonce n i t e) = u.2 (.nonce n i t e) := by
  have one {y : In p π} (hy : isNonce (.inr y) = false) (f : y.Out → Book p.N π × Log p π) :
      ((lawWith (ro In.law) ((fun v => (v, f v)) <$> call y) u.2).map fun r => (r.1.1, r.1.2, r.2)).map (fun r => (r.1, r.2.1, erase r.2.2)) =
        (lawWith (ro In.law) ((fun v => (v, f v)) <$> call y) (erase u.2)).map (fun r => (r.1.1, r.1.2, r.2)) ∧
      ∀ r ∈ ((lawWith (ro In.law) ((fun v => (v, f v)) <$> call y) u.2).map fun r => ((r.1.1, r.1.2, r.2) : _ × Low p π)).support, ∀ n i t e,
        r.2.2 (.nonce n i t e) = u.2 (.nonce n i t e) := by
    simp only [lawWith_map, lawWith_call, PMF.map_comp, ← ro_erase hy]
    refine ⟨rfl, fun r hr n i t e => ?_⟩
    obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    show w.2 _ = _
    rw [(mem_ro _ hw).1, update_of_ne (by rintro rfl; cases hy)]
  rcases x with x | x
  · simp only [step₁, under, hand, lawWith_map, PMF.map_comp]
    rw [service_shut, lawWith_closed, lawWith_closed]
    simp only [PMF.map_comp]
    refine ⟨rfl, fun r hr n i t e => ?_⟩
    obtain ⟨w, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    rfl
  · cases x <;> first | exact one h _ | cases h
theorem calm_any (non non' : Src p π) {c : Code p π α} (h : c.Calls isNonce 0) (u) : lawWith (step₁ z non) c u = lawWith (step₁ z non') c u := by
  induction c generalizing u with
  | ret => rfl
  | draw l k ih => exact congrArg l.bind (funext fun b => ih b (h b) u)
  | ask x k ih =>
    have e : isNonce x = false := by simpa using h.1
    show (step₁ z non x u).bind _ = (step₁ z non' x u).bind _
    rw [step₁_calm z non non' e]
    exact congrArg _ (funext fun r => ih r.1 (by simpa [e] using h.2 r.1) r.2)
theorem fresh_cases {n} {P P' : α → Prop} {x} {k : _ → Code p π α} (h : Fresh n P P' (.ask x k)) :
    (isNonce x = false ∧ ∀ v, Fresh n P P' (k v)) ∨ ∃ i t e, ∃ e' : x = .inr (.nonce n i t e), n < p.procs ∧ ∀ v, Calm P (k v) := by
  rcases x with x | x
  · exact .inl ⟨rfl, h⟩
  · cases x <;> first | exact .inl ⟨rfl, h⟩ | (obtain ⟨rfl, a, b⟩ := h; exact .inr ⟨_, _, _, rfl, a, b⟩)
theorem fresh_erase {n} {P P' : α → Prop} {c : Code p π α} (h : Fresh n P P' c) (u : Low p π) (hu : c.Calls isNonce 0 ∨ ∀ i t e, u.2 (.nonce n i t e) = none) :
    (lawWith (step₁ z tabled) c u).map (fun r => (r.1, r.2.1, erase r.2.2)) = lawWith (step₁ z sampled) c (u.1, erase u.2) ∧
    ∀ r ∈ (lawWith (step₁ z tabled) c u).support, (P r.1 ∨ P' r.1 ∧ ∀ i t e, r.2.2 (.nonce n i t e) = u.2 (.nonce n i t e)) ∧
      ∀ m ≠ n, ∀ i t e, r.2.2 (.nonce m i t e) = u.2 (.nonce m i t e) := by
  induction c generalizing u P' with
  | ret a => exact ⟨PMF.pure_map _ _, fun r hr => by rw [mem_lawWith_pure.1 hr]; exact ⟨.inr ⟨h, fun _ _ _ => rfl⟩, fun _ _ _ _ _ => rfl⟩⟩
  | draw l k ih =>
    refine ⟨(PMF.map_bind ..).trans (congrArg l.bind (funext fun b => (ih b (h b) u (hu.imp_left (· b))).1)), fun r hr => ?_⟩
    obtain ⟨b, -, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    exact (ih b (h b) u (hu.imp_left (· b))).2 r hr
  | ask x k ih =>
    rcases fresh_cases h with ⟨e, h⟩ | ⟨i, t, e, rfl, -, h⟩
    · obtain ⟨a, b⟩ := step₁_erase z tabled e u
      have hu' r (hr : r ∈ (step₁ z tabled x u).support) : (k r.1).Calls isNonce 0 ∨ ∀ i t e, r.2.2 (.nonce n i t e) = none :=
        hu.imp (fun h => by simpa [e] using h.2 r.1) fun h i t e => (b r hr ..).trans (h i t e)
      refine ⟨?_, fun r hr => ?_⟩
      · show ((step₁ z tabled x u).bind _).map _ = (step₁ z sampled x _).bind _
        rw [PMF.map_bind, ← step₁_calm z tabled sampled e, ← a, PMF.bind_map]
        exact bind_congr_support _ fun r hr => (ih r.1 (h _) r.2 (hu' r hr)).1
      · obtain ⟨w, hw, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
        obtain ⟨c, d⟩ := (ih w.1 (h _) w.2 (hu' w hw)).2 r hr
        exact ⟨c.imp_right fun c => ⟨c.1, fun i t e => (c.2 i t e).trans (b w hw ..)⟩, fun m hm i t e => (d m hm i t e).trans (b w hw ..)⟩
    · have hu := (hu.resolve_left fun a => absurd a.1 (by simp [isNonce])) i t e
      have s : step₁ z tabled (.inr (.nonce n i t e)) u = (unif Digest).map fun v => (v, u.1, update u.2 (.nonce n i t e) (some v)) := by
        simp only [step₁, under, hand, tabled, lawWith_map, lawWith_call, ro_none _ hu, PMF.map_comp]; rfl
      refine ⟨?_, fun r hr => ?_⟩
      · show ((step₁ z tabled _ u).bind _).map _ = (step₁ z sampled _ _).bind _
        rw [PMF.map_bind, s, PMF.bind_map]
        simp only [step₁, under, hand, sampled, lawWith_map, lawWith_sample, PMF.map_comp, PMF.bind_map]
        refine congrArg _ (funext fun v => ((ih v (h v).fresh _ (.inl (h v).1)).1.trans ?_))
        congr 2; funext y; cases y <;> simp [erase]
      · obtain ⟨w, hw, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
        rw [s] at hw
        obtain ⟨v, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hw
        obtain ⟨c, d⟩ := (ih v (h v).fresh _ (.inl (h v).1)).2 r hr
        exact ⟨.inl (c.elim id (·.1)), fun m hm i t e => (d m hm i t e).trans (update_of_ne (a := In.nonce m i t e) (by simp [hm]) ..)⟩
theorem given_step (ν) (n i t e) (u : Low p π) : step₁ z (given ν) (.inr (.nonce n i t e)) u = .pure (nth ν n, u) := PMF.pure_map _ _
theorem fresh_given {n} {P P' : α → Prop} {c : Code p π α} (h : Fresh n P P' c) (u : Low p π) :
    (∀ ν ν' r, nth ν n = nth ν' n ∨ ¬ P r.1 → lawWith (step₁ z (given ν)) c u r = lawWith (step₁ z (given ν')) c u r) ∧
    lawWith (step₁ z sampled) c u = (unif (Fin p.procs → Digest)).bind (fun ν => lawWith (step₁ z (given ν)) c u) ∧
    ∀ non, ∀ r ∈ (lawWith (step₁ z non) c u).support, P r.1 ∨ P' r.1 := by
  induction c generalizing u with
  | ret a => exact ⟨fun _ _ _ _ => rfl, (PMF.bind_const _ _).symm, fun _ r hr => by rw [mem_lawWith_pure.1 hr]; exact .inr h⟩
  | draw l k ih =>
    refine ⟨fun ν ν' r e => ?_, (congrArg l.bind (funext fun b => (ih b (h b) u).2.1)).trans (PMF.bind_comm ..), fun non r hr => ?_⟩
    · simp only [lawWith, PMF.bind_apply, fun b => (ih b (h b) u).1 ν ν' r e]
    · obtain ⟨b, -, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
      exact (ih b (h b) u).2.2 non r hr
  | ask x k ih =>
    rcases fresh_cases h with ⟨e, h⟩ | ⟨i, t, e, rfl, hn, h⟩
    · refine ⟨fun ν ν' r a => ?_, ?_, fun non r hr => ?_⟩
      · simp only [lawWith, PMF.bind_apply, step₁_calm z (given ν) (given ν') e, fun w : _ × Low p π => (ih w.1 (h _) w.2).1 ν ν' r a]
      · simp only [lawWith, fun ν => step₁_calm z (given ν) sampled e, fun w : _ × Low p π => (ih w.1 (h _) w.2).2.1]
        exact PMF.bind_comm ..
      · obtain ⟨w, -, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
        exact (ih w.1 (h _) w.2).2.2 non r hr
    · refine ⟨fun ν ν' r a => ?_, ?_, fun non r hr => ?_⟩
      · simp only [lawWith, given_step, PMF.pure_bind]
        rcases a with a | a
        · rw [a, calm_any z _ (given ν') (h _).1]
        · have no (ν) : lawWith (step₁ z (given ν)) (k (nth ν n)) u r = 0 := by
            by_contra m; exact a (lawWith_leaves (h _).2 u r ((PMF.mem_support_iff _ _).2 m))
          rw [no, no]
      · simp only [lawWith, given_step, PMF.pure_bind, fun ν => calm_any z (given ν) sampled (h (nth ν n)).1]
        refine ext_mean fun φ => ?_
        rw [mean_bind, mean_bind]
        refine Eq.trans ?_ (by convert (Late.Chain.resample (V := fun _ : Fin p.procs => Digest) ⟨n, hn⟩ _).symm)
        simp only [step₁, under, hand, sampled, lawWith_map, lawWith_sample, mean_map, nth, hn, dif_pos, update_self, mean_const]
      · obtain ⟨w, -, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
        exact .inl (lawWith_leaves (h _).2 _ r hr)
end Gyre.Keyed.Typed.Lifted
