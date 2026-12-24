import MoulinUnaided.Proof.WireKeys.Beside
import MoulinUnaided.Proof.WireKeys.Top
import MoulinUnaided.Proof.Many.Sim
import Common.Ladder.Proof.Each
/-! # Keys from the ideal exchange are ideal keys -/
noncomputable section
namespace MoulinUnaided.Exchanges
open Classical Function Common Common.Channels Common.Threshold Suite Many
open WireKeys (keyedHost game_draw)
theorem leaves_first {Z Z' σ α : Type} {R : Z → Type} {R' : Z' → Type} {P : α → Prop} {q : Prog Z R α} (l : Leaves P q)
    (h : (x : Z) → σ → Prog Z' R' (R x × σ)) (s) : Leaves (P ·.1) (q.serve h s) := by
  induction q generalizing s with
  | ret => exact l
  | draw d k ih => exact fun b => ih b (l b) s
  | ask x k ih => exact (Leaves.of_forall (P := fun _ => True) (fun _ => trivial) _).bind fun r _ => ih r.1 (l _) r.2
section
variable {τ : Types} [LinearOrder τ.Id] {O K₀ X α : Type} {RO : O → Type} {ρ : Rounds τ.Id} {P : Protocol τ O RO ρ} {Γ : Suite ρ}
  {κ : Capsule K₀} {σ : Slots} [AddCommGroup Γ.K] (party : Fin σ.U → τ.Id) (F₀ : K₀ → Half κ σ (Context κ X Γ) → Γ.K)
  (w : (Fin σ.U → κ.EK × κ.DK) × (Fin σ.n → κ.CT × K₀))
abbrev Entry (κ : Capsule K₀) (σ : Slots) (X : Type) (Γ : Suite ρ) := (Fin σ.n × κ.CT × κ.CT) ⊕ Fin σ.n × Context κ X Γ
abbrev Table (κ : Capsule K₀) (σ : Slots) (X : Type) (Γ : Suite ρ) := Origins κ σ (Context κ X Γ) Γ.K
def chosen (s : Fin σ.n) : Fin σ.n := (Channels.slotOf (fun s => (w.2 s).1) (σ.host s) (w.2 s).1 none).getD s
omit [LinearOrder τ.Id] in
theorem chosen_spec (s) : Channels.slotOf (fun s => (w.2 s).1) (σ.host s) (w.2 s).1 none = some (chosen w s) ∧ σ.host (chosen w s) = σ.host s := by
  have h : ∃ t, σ.host t = σ.host s ∧ (w.2 t).1 = (w.2 s).1 := ⟨s, rfl, rfl⟩
  have e : Channels.slotOf (fun s => (w.2 s).1) (σ.host s) (w.2 s).1 none = some h.choose := by
    unfold Channels.slotOf; rw [if_neg (by simp), dif_pos h]
  rw [chosen, e]; exact ⟨rfl, h.choose_spec.1⟩
def left (y : Calls O κ σ X Γ) (u : (Taken σ Γ × Prop) × Table κ σ X Γ) : Prog O RO (Calls.Ans RO κ σ X Γ y × (Taken σ Γ × Prop) × Table κ σ X Γ) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (onStarts party (fun j => (w.1 j).1) y u.1).serve (byOrigin F₀ (fun s => (w.2 s).1) fun j => (w.1 j).2) u.2
def right (y : Calls O κ σ X Γ) (v : Table κ σ X Γ × (Γ.Handle → Option Γ.K)) :
    Prog O RO (Calls.Ans RO κ σ X Γ y × Table κ σ X Γ × (Γ.Handle → Option Γ.K)) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (pubOpen F₀ w y v.1).serve keyedHost v.2
/-- The tables agree on the halves for corrupt senders, and the key of a pair is the sum of its two entries. -/
def Good (u : (Taken σ Γ × Prop) × Table κ σ X Γ) (v : Table κ σ X Γ × (Γ.Handle → Option Γ.K)) : Prop :=
  (∀ s x, u.2 (.inr (s, .inl x)) = v.1 (.inr (s, .inl x))) ∧ (∀ h p, u.1.1 h = some p → σ.host p.1 ≠ σ.host p.2) ∧
  ∀ h, (v.2 h = none ∧ ∀ s y, u.2 (.inr (s, .inr (h, y))) = none) ∨ ∃ s s' a b, u.1.1 h = some (s, s') ∧
    u.2 (.inr (chosen w s, .inr (h, false, (w.2 s).1, (w.2 s').1))) = some a ∧ u.2 (.inr (chosen w s', .inr (h, true, (w.2 s).1, (w.2 s').1))) = some b ∧
    v.2 h = some (a + b)
omit [LinearOrder τ.Id] in
theorem sum_draw {β γ : Type} {T : β → γ → Prop} {k : Γ.K → Γ.K → Prog O RO β} {k' : Γ.K → Prog O RO γ} (h : ∀ a b, Many.Half T (k a b) (k' (a + b))) :
    Many.Half T (.draw (unif _) fun a => .draw (unif _) (k a)) (.draw (unif _) k') := fun f f' hf => by
  refine (Prog.Le.draw _ fun a => Prog.Le.draw _ fun b => h a b f f' hf).trans fun s H z => le_of_eq (congrArg (PMF.toOuterMeasure · _) ?_)
  simp only [Prog.bind, lawWith]
  refine (congrArg (PMF.bind _) (funext fun a => ?_)).trans (PMF.bind_const ..)
  exact (PMF.bind_map (unif Γ.K) (a + ·) fun b => lawWith H ((k' b).bind f') z).symm.trans (by rw [Ladder.unif_add_left])
def setAt {A B : Type} (T : A → Option B) (x : A) (y : B) : A → Option B := update T x (some y)
theorem setAt_self {A B : Type} {T : A → Option B} {x y} : setAt T x y x = some y := update_self ..
theorem setAt_ne {A B : Type} {T : A → Option B} {x x' y} (h : x' ≠ x) : setAt T x y x' = T x' := update_of_ne h ..
theorem lookup_none {A B : Type} [Fintype B] [Nonempty B] {T : A → Option B} {x} (h : T x = none) :
    (lookup T x : Prog O RO _) = .draw (unif B) fun y => .ret (y, setAt T x y) := by unfold lookup; rw [h]; rfl
theorem lookup_some {A B : Type} [Fintype B] [Nonempty B] {T : A → Option B} {x y} (h : T x = some y) :
    (lookup T x : Prog O RO _) = .ret (y, T) := by unfold lookup; rw [h]; rfl
variable {party F₀ w}
theorem left_stream {h x T lost U s s'} (e : T h = some (s, s')) : left (RO := RO) party F₀ w (.inr (h, x)) ((T, lost), U) =
    (lookup U (.inr (chosen w s, .inr (h, false, (w.2 s).1, (w.2 s').1)))).bind fun r =>
      (lookup r.2 (.inr (chosen w s', .inr (h, true, (w.2 s).1, (w.2 s').1)))).bind fun r' => .ret (Γ.F (r.1 + r'.1) (Γ.hashed x), (T, lost), r'.2) := by
  simp only [left, onStarts, e, Prog.serve, byOrigin, (chosen_spec w _).1, Option.elim, Prog.pure_eq, Prog.bind_ret_left, Prog.map_eq,
    Prog.bind_assoc]
omit [LinearOrder τ.Id] in
theorem right_stream {h x U K} : right (RO := RO) F₀ w (.inr (h, x)) (U, K) = (lookup K h).bind fun r => .ret (Γ.F r.1 (Γ.hashed x), U, r.2) := by
  simp only [right, pubOpen, Prog.serve, keyedHost, Prog.map_eq, Prog.bind_assoc, Prog.bind_ret_left]
theorem step {y : Calls O κ σ X Γ} {u v} (g : Good w u v) (ok : ∀ h x, y = .inr (h, x) → u.1.1 h ≠ none) :
    Many.Half (fun r r' => r.1 = r'.1 ∧ Good w r.2 r'.2) (left (RO := RO) party F₀ w y u) (right F₀ w y v) := by
  obtain ⟨⟨T, lost⟩, U⟩ := u; obtain ⟨U', K⟩ := v; obtain ⟨a, b, c⟩ := g
  dsimp only at a b c ok
  rcases y with (y | (_ | s | ⟨j, d, x⟩) | ⟨h, s, s'⟩) | ⟨h, x⟩
  · exact .ask y fun _ => .ret ⟨rfl, a, b, c⟩
  · exact .ret ⟨rfl, a, b, c⟩
  · exact .ret ⟨rfl, a, b, c⟩
  · simp only [left, right, onStarts, pubOpen, publicSide, Prog.serve, byOrigin]
    cases Channels.slotOf (fun s => (w.2 s).1) j d none with
    | none => exact .ret ⟨rfl, a, b, c⟩
    | some t =>
      simp only [Option.elim]
      cases e : U' (.inr (t, .inl x))
      · rw [lookup_none e, lookup_none ((a t x).trans e)]
        refine .draw _ fun y => .ret ⟨rfl, fun s z => ?_, b, fun h => ?_⟩
        · show setAt .. = setAt ..
          by_cases q : (Sum.inr (s, .inl z) : Entry κ σ X Γ) = .inr (t, .inl x)
          exacts [by rw [q, setAt_self, setAt_self], by rw [setAt_ne q, setAt_ne q]; exact a s z]
        · have o (s y') : setAt U (.inr (t, .inl x)) y (.inr (s, .inr y')) = U (.inr (s, .inr y')) := setAt_ne nofun
          simpa only [o] using c h
      · rw [lookup_some e, lookup_some ((a t x).trans e)]; exact .ret ⟨rfl, a, b, c⟩
  · refine .ret ⟨rfl, a, fun h' p e => ?_, fun h' => (c h').imp_right fun ⟨t, t', x, y, e, r⟩ => ⟨t, t', x, y, ?_, r⟩⟩ <;> dsimp only at * <;>
      split_ifs at * with f
    · by_cases q : h' = h
      · subst q; rw [update_self] at e; cases e; exact f.2.1
      · exact b h' p ((update_of_ne q ..).symm.trans e)
    · exact b h' p e
    · exact (update_of_ne (fun q => nomatch (q ▸ e).symm.trans f.1) ..).trans e
    · exact e
  obtain ⟨⟨s, s'⟩, e⟩ := Option.ne_none_iff_exists'.1 (ok h x rfl)
  rw [left_stream e, right_stream]
  rcases c h with ⟨n, z⟩ | ⟨t, t', x', y', e', f, f', n⟩
  swap
  · cases e.symm.trans e'
    rw [lookup_some f, Prog.bind_ret_left, lookup_some f', lookup_some n]
    exact .ret ⟨rfl, a, b, c⟩
  have ne : (Sum.inr (chosen w s', .inr (h, true, (w.2 s).1, (w.2 s').1)) : Entry κ σ X Γ) ≠ .inr (chosen w s, .inr (h, false, (w.2 s).1, (w.2 s').1)) :=
    fun q => b h _ e ((chosen_spec w s).2.symm.trans ((congrArg σ.host (Prod.mk.inj (Sum.inr.inj q)).1).symm.trans (chosen_spec w s').2))
  rw [lookup_none (z ..), lookup_none n]
  simp only [Prog.bind, lookup_none ((setAt_ne ne).trans (z ..))]
  refine sum_draw fun x' y' => .ret ⟨rfl, fun t y => ((setAt_ne (by simp)).trans (setAt_ne (by simp))).trans (a t y), b, fun h' => ?_⟩
  by_cases q : h' = h
  · subst q; exact .inr ⟨s, s', x', y', e, (setAt_ne ne.symm).trans setAt_self, setAt_self, setAt_self⟩
  · have other {t d v d'} : (Sum.inr (t, .inr (h', d)) : Entry κ σ X Γ) ≠ .inr (v, .inr (h, d')) :=
      fun p => q (Prod.mk.inj (Sum.inr.inj (Prod.mk.inj (Sum.inr.inj p)).2)).1
    simpa only [setAt_ne q, setAt_ne other] using c h'
theorem stays {β : Type} (D : Prog (Calls O κ σ X Γ) (Calls.Ans RO κ σ X Γ) β) {u} (h : u.1.2) : Leaves (·.2.1.2) (D.serve (left party F₀ w) u) := by
  refine Leaves.serve (B := fun u => u.1.2) _ (fun y u h => ?_) D u h
  unfold left
  refine .map _ (leaves_first (P := fun r : _ × Taken σ Γ × Prop => r.2.2) ?_ _ _)
  rcases y with (_ | (_ | _ | _) | _) | ⟨k, _⟩
  exacts [fun _ => h, h, fun _ => h, fun _ => h, h, by
    simp only [onStarts]; split; exacts [fun _ _ _ _ => h, trivial]]
theorem runs (D : Prog (Calls O κ σ X Γ) (Calls.Ans RO κ σ X Γ) Prop) {u v} (g : Good w u v) :
    ((D.serve (left party F₀ w) u).bind fun r => .ret (r.1 ∧ ¬ r.2.1.2)).Le ((D.serve (right F₀ w) v).bind fun r => .ret r.1) := by
  induction D generalizing u v with
  | ret => exact .ret And.left
  | draw d k ih => exact .draw d fun b => ih b g
  | ask y k ih =>
    simp only [Prog.serve, Prog.bind_assoc]
    by_cases ok : ∀ h x, y = .inr (h, x) → u.1.1 h ≠ none
    · exact step g ok _ _ fun r r' ⟨e, g'⟩ => e ▸ ih _ g'
    · push Not at ok
      obtain ⟨h, x, rfl, e⟩ := ok
      simp only [left, onStarts, e]
      exact (Prog.Never.bind ((stays _ trivial).mono fun _ l => .ret fun a => a.2 l)).le _
variable (party F₀)
theorem ideal_le (M : Model P.onBoard) (E : Env O RO) (C win) (A : Starting P Γ κ σ X α) :
    E.Pr (idealKeys F₀ (started party (leftOpen M C win A))) ≤ (wired M).adv E C win.onWire (alone F₀ A) := by
  have h (D : Prog (Opened O Γ) (OpenedAns RO Γ) Prop) : (toPrf D).serve (underKeys Γ.F) (fun _ => none) = D.serve keyedHost fun _ => none := by
    rw [toPrf, serve_via]
    refine congrArg (fun h => D.serve h _) (funext fun y => funext fun T => ?_)
    cases y <;> exact bind_pure (m := Prog _ _) _
  have swap : (sample drawAll >>= fun w => openGame M C win fun x => Prod.fst <$> (A x).serve (passing F₀ w) fun _ => none).Same
      (openGame M C win (alone F₀ A)) := game_draw _ _ _ _ _
  rw [show (wired M).adv E C win.onWire (alone F₀ A) = _ from glueKeys M E C win _, h]
  refine le_of_le_of_eq (Prog.Le.pr E ?_) (((swap.serve keyedHost fun _ => none).map Prod.fst).pr E)
  rw [serve_seq, serve_sample, bind_map_left, _root_.map_bind]
  refine Prog.Le.draw _ fun w => ?_
  have := runs (party := party) (F₀ := F₀) (w := w) (leftOpen M C win A) (u := ((fun _ => none, False), fun _ => none)) (v := (fun _ => none, fun _ => none))
    ⟨fun _ _ => rfl, nofun, fun _ => .inl ⟨rfl, fun _ _ => rfl⟩⟩
  show Prog.Le (Prod.fst <$> Prog.serve _ (_ <$> _) _) (Prod.fst <$> Prog.serve _ _ _)
  rw [← open_alone, serve_map, serve_map, serve_serve_pair, serve_serve_pair]
  simp only [Functor.map_map]
  exact this
theorem calls_alone {A : Starting P Γ κ σ X α} {o o' m} (h : ∀ w, (A w).Calls o m) (e : ∀ x, o' x → o (.inl x)) (w) : (alone F₀ A w).Calls o' m := by
  refine .sample_bind fun k => Prog.Calls.map ((Prog.Calls.serve (k := 1) (fun y U => ?_) (h w) _).mono (one_mul m).le)
  rcases y with y | (_ | _ | ⟨j, c, x⟩) | _
  · refine ((Prog.Calls.call y).mono ?_).map
    cases a : o' y; exacts [Nat.zero_le _, by simp [e y a]]
  any_goals trivial
  simp only [passing, publicSide, byOrigin, lookup]
  cases Channels.slotOf (fun s => (k.2 s).1) j c none; · trivial
  simp only [Option.elim]; split; exacts [trivial, fun _ => trivial]
end
open Moulin in
theorem toIdeal_of (many : ManyKeys) (pair : PairKeys) : ToIdeal := by
  intro f Q C K₀ X _ _ _ κ σ party F₀ A B
  refine ⟨?_, fun o m h => calls_alone F₀ h fun _ => id⟩
  have a := pair _ K₀ (Octets 32) _ _ κ σ (.random IdealSigner.Oracle.law) F₀ (network f Q C party A)
  rw [many _ _ _ _ _ _ _ _ _ _ (WireKeys.handles_all _ ∅), Fintype.card_fin] at a
  have b : (Env.random IdealSigner.Oracle.law).Pr (idealKeys F₀ (network f Q C party A)) ≤ _ := ideal_le (τ := τ) (Γ := suite f) party F₀ (model Q) _ C _ A
  have : (wired (model Q)).adv (.random IdealSigner.Oracle.law) C (LogGoal.onWire (Γ := suite f)
    (onLog ((model Q).unanswered 4) (fun _ => .init, (.empty, 0), .init _))) B = wireForgery f Q C B :=
    congrArg ((wired (model Q)).adv _ C · B) (funext₂ fun a g => (via_self _).trans (by
      simp only [Model.unanswered, Model.forged, onLog, valid_eq, new_eq, answered_eq]))
  unfold forgeryOnKeys keyTerms oneKey
  linarith
theorem secure_of (t : ToIdeal) (k : WireOneKey) (s : MoulinUnaided.Secure) : Secure := by
  intro f Q C K₀ X _ _ _ κ σ party F₀ A α st n M hQ hα le hs hg hn hM cap A' B extra
  have a := (t f Q C K₀ X κ σ party F₀ A).1
  have b := k f Q C A' st ⟨le, calls_alone F₀ hs fun x => by cases x <;> exact id,
    calls_alone F₀ hg fun x => by rcases x with _ | _ | _ | ⟨_, _ | _ | _ | _⟩ <;> exact id⟩
  have calls := sameCalls τ _ _ _ rounds (protocol Q) (suite f) A' 2
  have c := s Q C (simulator 2 A') α n (5 * M) ⟨hQ, hα, fun w => (((calls n).1 _ _ _ (calls_alone F₀ hn fun _ => id) w).of_le fun x => by
    rcases x with _ | _ | _ | ⟨_, _ | _⟩ <;> exact id).law, fun w => ((calls M).2 (calls_alone F₀ hM fun _ => id) w).law, by omega⟩
  exact ⟨by linarith [c.1], by linarith [c.2]⟩
end MoulinUnaided.Exchanges
