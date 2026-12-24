import Rime.Turns.Proof.Late.Sign
import Rime.Turns.Proof.Plain.Top
/-! # Rime in turns: a quorum win is a win below -/
open Common Common.Hop
noncomputable section
namespace Rime.Turns
open Classical Finset Function Shared.Games Common
open scoped ENNReal
open Rime.Masked (setting Wraps Session Values)
variable {ρ : Row} {W : World ρ.n} {T : ℕ} {t : Lo ρ W} {ts : Si ρ W T} {form : Form} {pts : Pts ρ W T} {S S' : Sh ρ W T}
  {a : Above ρ W T} {d : DS ρ W} {g : Group (setting ρ W)} {L : Place ρ → Link ρ W T} {C' : PieceSet (setting ρ W)}
theorem earlyCode_injective : Injective (earlyCode (ρ := ρ)) := fun p q e => by
  have := congrArg List.length e
  simp only [earlyCode, List.length_replicate, add_left_inj, Encodable.encode_inj, Prod.mk.injEq] at this
  exact Prod.ext this.1 (funext fun j => Fin.ext (congrFun (List.ofFn_injective this.2) j))
theorem read_code (p : Place ρ × Seed) : earlyRead (earlyCode p) = some p := by
  have h : ∃ q, earlyCode q = earlyCode p := ⟨p, rfl⟩
  rw [earlyRead, dif_pos h, earlyCode_injective h.choose_spec]
theorem read_nil : earlyRead (ρ := ρ) [] = none := dif_neg fun ⟨_, e⟩ => by simp [earlyCode, List.replicate_succ] at e
/-- The signer set of a bound session whose keys were all sent is a quorum, once its workers approved. -/
theorem quorate (X : Loose t ts form pts S a d S') (cl : Clear t ts pts) (hg : d.group = some g) {j b} (B : Bnd t ts g pts a.log j b)
    (s : SentAll ts a.sent b.x) (wk : ∀ p ∈ b.x.Wk.1, p ∉ W.C → Approved a.log p (format b.ctx b.M)) : Quorate T a.log (format b.ctx b.M) := by
  obtain ⟨k, salt, G, -, nt, hj⟩ := B
  obtain ⟨e₁, e₂, e₃, -⟩ := G.note
  refine b.x.S.2.ge.trans (card_le_card fun p hp => mem_filter.2 ⟨mem_univ _, or_iff_not_imp_left.2 fun c => ?_⟩)
  by_cases m : p ∈ b.x.Wk.1
  · exact wk p m c
  · obtain ⟨g', msg, x, y, z, v⟩ := X.sent _ (s p (by
      rw [Gate.needs, e₁, if_neg hj]; exact mem_sdiff.2 ⟨mem_erase.2 ⟨fun e => m (e ▸ G.mem), mem_sdiff.2 ⟨hp, m⟩⟩, c⟩))
    cases hg.symm.trans x
    rw [← cl.ap v nt.1 (z.symm.trans (by rw [e₂, e₃]; rfl))]
    exact .inr y
theorem not_complete (few : #W.C < ρ.t) (h : Base t ts L a d) (X : Loose t ts .gates pts S a d S') (cl : Clear t ts pts)
    (hg : d.group = some g) {msg} (c : Complete d.log msg) : Quorate T a.log msg := by
  obtain ⟨Wk, ct, all⟩ := c
  obtain ⟨j, m, hj⟩ := exists_honest few Wk
  obtain ⟨g', b, x, B, e, s⟩ := X.binds _ _ _ _ (all j m hj)
  cases hg.symm.trans x
  obtain ⟨rfl, rfl, rfl⟩ := Note.bind.inj e
  exact quorate X cl hg B (s rfl) fun p hp c => .inl ⟨_, _, h.sub _ (all p hp c)⟩
theorem not_released (few : #W.C < ρ.t) (X : Loose t ts .tags pts S a d S') (cl : Clear t ts pts)
    (hg : d.group = some g) {msg x} (c : Masked.Released d.log msg x) : Quorate T a.log msg := by
  obtain ⟨Wk, ct, n, ⟨j₁, m₁⟩, all⟩ := c
  obtain ⟨g', b₁, x₁, ⟨k₁, s₁, G₁, -, n₁, -⟩, e, -⟩ := X.binds _ _ _ _ m₁
  cases hg.symm.trans x₁
  obtain ⟨rfl, rfl, rfl⟩ := Note.bind.inj e
  have one (j) (m : j ∈ b₁.x.Wk.1) (hj : j ∉ W.C) : ∃ b, Bnd t ts g pts a.log j b ∧ SentAll ts a.sent b.x ∧ b.x.Wk = b₁.x.Wk ∧
      format b.ctx b.M = format b₁.ctx b₁.M := by
    obtain ⟨p, z, -⟩ := all j m hj
    obtain ⟨g', b, x, B, e, s⟩ := X.answers rfl _ _ _ z
    cases hg.symm.trans x
    obtain ⟨k, salt, G, y, nt, v⟩ := B
    exact ⟨b, ⟨k, salt, G, y, nt, v⟩, s, (cl.session G G₁ nt n₁ e).1, (cl.session G G₁ nt n₁ e).2.1⟩
  obtain ⟨j, m, hj⟩ := exists_honest few b₁.x.Wk
  obtain ⟨b, B, s, e₁, e₂⟩ := one j m hj
  rw [← e₂]
  refine quorate X cl hg B s fun p hp c => ?_
  obtain ⟨b', ⟨_, _, -, y, -⟩, -, -, e⟩ := one p (e₁ ▸ hp) c
  exact .inl ⟨_, _, by rw [e₂, ← e]; exact y⟩
def semB (t : Lo ρ W) (ts : Si ρ W T) : (z : Both ρ W T) → Sh ρ W T → PMF (z.Ans × Sh ρ W T)
  | .inl z, S => .pure (t z, S)
  | .inr z, S => sideAt ts z S
theorem law_reads (l : Pts ρ W T) (w : ∀ z ∈ l, watch z) : lawWith (semB t ts) (reads l) S = .pure (l.map fun z => ⟨z, tab t ts z⟩, S) := by
  induction l with
  | nil => rfl
  | cons z l ih =>
    have e : semB t ts z S = .pure (tab t ts z, S) := by
      have := w z List.mem_cons_self
      rcases z with z | (_ | _ | _ | _) <;> first | rfl | cases this
    show (semB t ts z S).bind _ = _
    rw [e, PMF.pure_bind]; exact law_then_map (ih fun y hy => w y (List.mem_cons_of_mem _ hy)) _
theorem verdict_via {Q : Type} {R : Q → Type} (Tn : Signer (setting ρ W)) (hash : Bytes → Prog Q R Out) (c k l ctx M x y) :
    verdict Tn c hash k l ctx M x y = (verdict Tn c call k l ctx M x y : P Bool).via hash := by
  have point (msg y) : pointOf hash k msg y = (pointOf call k msg y : P _).via hash := by
    unfold pointOf
    cases Strong.sigDecode y <;> simp [verify, recompute, digest]
  simp only [verdict, point, Hop.via_bind, Hop.via_pure]
abbrev Ls (ρ : Row) (W : World ρ.n) (T : ℕ) (form : Form) := (Mid ρ W T form × Gates.Sent ρ) × Sh ρ W T
def lastL (form : Form) (o : Dealt.Output) (s : Mid ρ W T form × Gates.Sent ρ) : Prog (Both ρ W T) Both.Ans Bool := do
  let b ← midLast form (fun y => call (Sum.inl (Dealt.Ora.f y))) o s.1
  (fun l => b && decide (Apart mark l)) <$> reads (s.1.2.filter watch)
def finL (t : Lo ρ W) (ts : Si ρ W T) (o : Dealt.Output) (s : Ls ρ W T form) : ℝ≥0∞ :=
  avg (lawWith (semB t ts) (lastL form o s.1) s.2) fun r => indB r.1
theorem finL_le {o} {s : Ls ρ W T form} {c : ℝ≥0∞} (h : ¬ s.1.1.1.lost → Clear t ts s.1.1.2 → ∀ g, s.1.1.1.group = some g → o.1.length < 256 →
    (pointAt t.f g.pk (format o.1 o.2.1) o.2.2.1).isSome → ¬ Quorate T s.1.1.1.log (format o.1 o.2.1) → 1 ≤ c) : finL t ts o s ≤ c := by
  have e (b : Bool) (m : lawWith (semB t ts) (midLast form (fun y => call (Sum.inl (Dealt.Ora.f y))) o s.1.1) s.2 = .pure (b, s.2))
      (i : b → Clear t ts s.1.1.2 → 1 ≤ c) : finL t ts o s ≤ c := by
    rw [finL, lastL, law_then m, law_then_map (law_reads _ fun z hz => (List.mem_filter.1 hz).2), avg_pure, indB]
    split_ifs with z
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at z
      exact i z.1 fun x hx y hy wx wy q => z.2 ⟨x, _⟩ (List.mem_map_of_mem (List.mem_filter.2 ⟨hx, wx⟩)) ⟨y, _⟩
        (List.mem_map_of_mem (List.mem_filter.2 ⟨hy, wy⟩)) q
    · exact zero_le
  by_cases lost : s.1.1.1.lost
  · exact e false (by rw [midLast, if_pos lost]; rfl) (by simp)
  rcases hg : s.1.1.1.group with _ | g
  · exact e false (by rw [midLast, if_neg lost, hg]; rfl) (by simp)
  refine e _ (by
    rw [midLast, if_neg lost, hg, Option.elim, verdict_via, law_still (t := t.f) fun _ => lawWith_call ..]
    erw [fixed_verdict t.f (fun _ => noDraw_call _) _ false]
    exact PMF.pure_map ..) fun z cl => ?_
  obtain ⟨z, x, hx, win⟩ := of_decide_eq_true z
  exact h lost cl g hg z (by rw [show pointAt t.f _ _ _ = some x from hx]; rfl) win
def lateOut (o : Dealt.Output) (s : Above ρ W T) : Dealt.Output := (o.1, o.2.1, o.2.2.1, s.early.elim [] earlyCode)
def lastR (form : Form) : Dealt.Output → DS ρ W → Prog (Low ρ W) Dealt.Ora.Ans Bool :=
  if form = .gates then wholeLast else finish _ .released
def lateRel (t : Lo ρ W) (ts : Si ρ W T) (s : Ls ρ W T form) (u : Rs ρ W T) : Prop := ∃ L, s.1.1.1 = u.1.2.up form true L u.1.1.log ∧
  s.1.2 = u.1.1.sent ∧ Base t ts L u.1.1 u.1.2 ∧ Extra t ts form s.1.1.2 s.2 u.1.1 u.1.2 u.2
theorem late_last (few : #W.C < ρ.t) (o) (s : Ls ρ W T form) (u) (r : lateRel t ts s u) : finL t ts o s ≤ finR t lateOut (lastR form) o u := by
  obtain ⟨⟨⟨s, pts⟩, σ⟩, S⟩ := s; obtain ⟨⟨a, d⟩, S'⟩ := u; obtain ⟨L, rfl, -, h, X, -⟩ := r
  refine finL_le fun lost cl g hg short pt nq => le_of_eq (Eq.symm ?_)
  replace lost : ¬ d.lost := lost
  replace hg : d.group = some g := hg
  rw [finR, lateOut, X.early, lastR]
  cases form
  · rw [if_pos rfl, wholeLast, if_neg lost, hg, Option.elim]
    erw [read_nil]
    rw [Option.elim, fixed_map, fixed_pointOf _ fun _ => noDraw_call _, PMF.pure_map, PMF.pure_apply, if_pos]
    exact (decide_eq_true ⟨short, pt, fun c => nq (not_complete few h X cl hg c)⟩).symm
  · rw [if_neg (by simp), finish, if_neg lost, hg, Option.elim]
    erw [fixed_verdict t (fun _ => noDraw_call _) _ false]
    rw [PMF.pure_apply, if_pos]
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 pt
    exact (decide_eq_true ⟨short, x, hx, fun c => nq (not_released few X cl hg c)⟩).symm
theorem won_last (o) (u : Rs ρ W T) (w : form = .gates ∧ WonAt t u.1.1 u.1.2) : 1 ≤ finR t lateOut (lastR form) o u := by
  obtain ⟨rfl, p, g, k, u', salt, e, ⟨hg, E, hs⟩, l, c, lost, -⟩ := w
  rw [finR, lateOut, e, lastR, if_pos rfl, wholeLast, if_neg lost, hg, Option.elim]
  erw [read_code]
  rw [Option.elim, opens, hs, l]
  dsimp only
  rw [fixed_bind, fixed_via_eval t (noDraw_serves k _)]
  erw [fixed_values t g ⟨p.1.1, u.1.2.ks p.1.1, E⟩ k]
  rw [PMF.pure_bind]
  exact le_of_eq ((PMF.pure_apply ..).trans (if_pos (decide_eq_true c).symm)).symm
end Rime.Turns
