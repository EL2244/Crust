import Graupel.Flat.Proof.Ending.Shut
/-! # Flat Graupel: the advance coin of an attempt stays unseen until its release -/
noncomputable section
namespace Graupel.Flat.Signer.End
open Classical Function Common Common.Hop
open Graupel.Proof.Sign (Caps Cover Held values phi yields_digest one_le_phi phi_nonneg)
open Graupel.Proof.Hops.Core (muOf avg_bind' avg_mul avg_add support_fixed)
open Graupel.Proof.Hops.Core.Anew (fixed_sample)
open Graupel.LastMessage (most unseen)
open Graupel.LastMessage.End (Won weigh avg_coin avg_accepted avg_tsum most_pos most_lt val_proj)
open scoped ENNReal
attribute [local irreducible] offsetPoint firstGood bestOffset
variable (C : Caps) (G : Answers) (k : Plain) (τ : Name)

/-! ## The game with the last writer of each point -/
abbrev Tag := Option (Name × Bool)
abbrev Full := Board × (Bytes → Tag)
abbrev tagged := ghost C G k fun τ b => (some (τ, b) : Tag)
abbrev tags (s : Full) := stamped G k (fun τ b => (some (τ, b) : Tag)) s
/-- The attempt τ wrote the point last, with the coin d, and the μ of the point was not released. -/
def hit (d : Bool) (o : Output) (s : Full) : ℝ≥0∞ :=
  event G k s.1.2 (fun z => s.2 z = some (τ, d) ∧ z.take 64 ∉ s.1.1.freed) o
theorem event_zero {set P o} (h : ∀ z, ¬ P z) : event G k set P o = 0 := if_neg fun ⟨_, _, u⟩ => h _ u.2.2
theorem event_mono {set P P' o} (h : ∀ z, P z → P' z) : event G k set P o ≤ event G k set P' o := by
  unfold event
  split_ifs with a b
  exacts [le_rfl, (b (a.imp fun f u => ⟨u.1, u.2.1, u.2.2.1, h _ u.2.2.2⟩)).elim, zero_le, le_rfl]
theorem tags_new (s : Full) (x z) (h : tags G k s x z = some (τ, true)) :
    s.2 z = some (τ, true) ∨ about x = some τ ∧ ∃ d, s.1.1.stage τ = .fixed d ∧ d.written = true := by
  rcases x with _ | _ | _ | ⟨τ', msg, W⟩ | _ | _ <;> try exact .inl h
  cases e : s.1.1.stage τ' <;> simp only [tags, stamped, e] at h <;> try exact .inl h
  unfold stamp at h
  split_ifs at h
  · obtain ⟨rfl, w⟩ := Prod.mk.inj (Option.some.inj h); exact .inr ⟨rfl, _, e, w⟩
  · exact .inl h
theorem tagged_moves (x) (s : Full) : ∀ r ∈ (tagged C G k x s).support, Moves C τ x s.1.1 r.2.1.1 ∧ r.2.2 = tags G k s x := by
  intro r' hr'
  obtain ⟨r, hr, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr'
  exact ⟨support_fixed G (serve_moves C _ _ τ x s.1.1 s.1.2) r hr, rfl⟩
/-- The attempt τ writes no more points under the coin true, and those that it wrote carry a released μ. -/
def Dead (s : Full) : Prop := s.1.1.stage τ ≠ .new ∧ (∀ d, s.1.1.stage τ = .fixed d → d.written = false) ∧
  ∀ z, s.2 z = some (τ, true) → z.take 64 ∈ s.1.1.freed
theorem hit_dead (p : Caller) (s) (h : Dead τ s) : val (tagged C G k) (hit G k τ true) p s = 0 := by
  refine Proof.Sign.SetAt.val_dead (fun s => ¬ Dead τ s) (fun x s h r hr => not_not.2 ?_)
    (fun _ _ h => event_zero G k fun z u => u.2 ((not_not.1 h).2.2 z u.1)) p s (not_not.2 h)
  obtain ⟨a, b, c⟩ := not_not.1 h
  obtain ⟨⟨f, -, m⟩, e⟩ := tagged_moves C G k τ x s r hr
  have last (z) (u : r.2.2 z = some (τ, true)) : z.take 64 ∈ r.2.1.1.freed :=
    (tags_new G k τ s x z (e ▸ u)).elim (fun u => f (c z u)) fun ⟨_, d, u, w⟩ => by rw [b d u] at w; cases w
  rcases m with m | ⟨y, _, -, rfl, m⟩ | m
  exacts [⟨m ▸ a, m ▸ b, last⟩, (a m.2.1).elim, ⟨m.2.1, fun d u => (m.2.2 d u).elim, last⟩]

/-! ## Two states that differ in the coin of τ alone -/
def Mute (h h' : Option Held) : Prop := h.map (·.2.1.v) = h'.map (·.2.1.v) ∧ ∀ a ∈ h', ∀ i, a.2.1.accepts i = false
def Pairs (d d' : Try) : Prop := ∃ h', d' = { d with held := h', written := false } ∧ Mute d.held h'
def Alike (P : Bytes → Prop) : Stage Try → Stage Try → Prop
  | .fixed d, .fixed d' => Pairs d d' ∧ ∀ μ, P μ
  | .opened μ d, .opened μ' d' => μ = μ' ∧ Pairs d d' ∧ P μ
  | .told μ d, .told μ' d' => μ = μ' ∧ Pairs d d' ∧ P μ
  | .over, .over => True
  | _, _ => _root_.False
theorem Alike.mono {P P' a a'} (h : Alike P a a') (u : ∀ μ, P μ → P' μ) : Alike P' a a' := by
  cases a <;> cases a' <;> try exact h
  exacts [⟨h.1, fun μ => u μ (h.2 μ)⟩, ⟨h.1, h.2.1, u _ h.2.2⟩, ⟨h.1, h.2.1, u _ h.2.2⟩]
def Twins (s s' : Full) : Prop := ∃ a, s'.1 = (s.1.1.put τ a, s.1.2) ∧ (∀ z, s.2 z = some (τ, true) → s'.2 z = some (τ, false)) ∧
  Alike (fun μ => ∀ z, s.2 z = some (τ, true) → z.take 64 = μ) (s.1.1.stage τ) a
theorem put_put {β δ : Type} (t : Tries β δ) (τ a b) : (t.put τ a).put τ b = t.put τ b :=
  congrArg (fun f => ({ t with stage := f } : Tries β δ)) (update_idem ..)
variable {s s' : Full}
theorem twins_off (x) (n : about x ≠ some τ) {F F'} (h : Twins τ s s') (u : ∀ r t t', Twins τ t t' → F (r, t) ≤ F' (r, t')) :
    avg (tagged C G k x s) F ≤ avg (tagged C G k x s') F' := by
  obtain ⟨⟨t, set⟩, w⟩ := s; obtain ⟨_, w'⟩ := s'
  obtain ⟨a, rfl, flag, alike⟩ := h
  have old (z) (e : tags G k ((t, set), w) x z = some (τ, true)) := (tags_new G k τ _ x z e).resolve_right fun c => n c.1
  simp only [tagged, ghost, answers, serve_off C _ _ τ x n, fixed_map, Proof.Hops.Core.avg_map]
  refine avg_le_avg fun r hr => u _ _ _ ⟨a, rfl, fun z e => ?_, ?_⟩
  · rcases x with _ | _ | _ | ⟨τ', msg, W⟩ | _ | _ <;> try exact flag z e
    have ne : τ' ≠ τ := fun e => n (congrArg some e)
    cases c : t.stage τ' <;> simp only [stamped, put_ne t ne, c] at e ⊢ <;> try exact flag z e
    unfold stamp at e ⊢
    split_ifs at e ⊢
    exacts [(ne (Prod.mk.inj (Option.some.inj e)).1).elim, flag z e]
  · rw [(support_fixed G (serve_moves C _ _ τ x t set) r hr).2.1 n]
    exact alike.mono fun μ c z e => c z (old z e)
theorem muted {x : Close} {d d'} (h : Pairs d d') : ¬ Released x d' := by
  obtain ⟨h', rfl, m⟩ := h
  rintro ⟨-, a, ha, shut, -⟩
  exact shut (.inr (by simp [Lock.Picked.rejected, m.2 a ha]))
theorem tells_le {d d'} (h : Pairs d d') (r set) {Φ Φ' : Option (Fin P4 × Try) → ℝ≥0∞} (none' : Φ none ≤ Φ' none)
    (some' : ∀ v e e', Pairs e e' → Φ (some (v, e)) ≤ Φ' (some (v, e'))) :
    avg (fixed G ((marked C k).tells d r set)) Φ ≤ avg (fixed G ((marked C k).tells d' r set)) Φ' := by
  obtain ⟨h', rfl, m⟩ := h
  show avg (fixed G (telling (blind k.1 (read call set)) d r)) Φ ≤ avg (fixed G (telling (blind k.1 (read call set)) _ r)) Φ'
  simp only [telling]
  split_ifs
  · rw [fixed_pure, fixed_pure, avg_pure, avg_pure]
    have := m.1
    cases e : d.held <;> cases h' <;> rw [e] at this <;> try cases this
    · exact none'
    · rename_i a a'
      simp only [Option.map]
      rw [show a.2.1.v = a'.2.1.v from Option.some.inj this]
      exact some' _ _ _ ⟨_, rfl, e ▸ m⟩
  · unfold blind
    rw [yields_pick (yields_seen G set), yields_pick (yields_seen G set)]
    dsimp only
    cases pickOf _ _ with
    | none => simp only [Option.elim, fixed_pure, avg_pure]; exact none'
    | some c =>
      simp only [Option.elim, fixed_map, Proof.Hops.Core.avg_map]
      exact avg_le_avg fun v _ => some' _ _ _ ⟨_, rfl, rfl, fun _ e _ => by cases e; rfl⟩
theorem twins_on (x) (n : about x = some τ) {F F'} (h : Twins τ s s') (u : ∀ r t t', Twins τ t t' → F (r, t) ≤ F' (r, t'))
    (dead : ∀ r t, Dead τ t → F (r, t) = 0) : avg (tagged C G k x s) F ≤ avg (tagged C G k x s') F' := by
  obtain ⟨⟨t, set⟩, w⟩ := s; obtain ⟨_, w'⟩ := s'
  obtain ⟨a, rfl, flag, alike⟩ := h
  dsimp only at flag alike
  have e' := put_self t τ a
  cases view C t x with
  | ora z => cases n
  | more x => cases n
  | fix x b h => cases n; rw [h.2.1] at alike; exact alike.elim
  | opens τ' msg W d h =>
    cases n; rw [h] at alike
    cases a <;> try exact alike.elim
    obtain ⟨⟨h', rfl, m⟩, no⟩ := alike
    simp only [tagged, ghost, answers, serve_opens _ _ _ _ h, serve_opens _ _ _ _ e', Proof.Hops.Core.avg_map, stamped, h, e']
    rw [yields_digest (hash := (marked C k).hash set) (yields_seen G set), yields_digest (hash := (marked C k).hash set) (yields_seen G set)]
    generalize hμ : muOf (seen G set) k.1.pk msg = μ
    have o (d : Try) : (marked C k).opens d μ W set =
      pure (d.gk, { d with μ := μ, W := W }, set.put (points k.1 μ W d.gk) d.values) := rfl
    simp only [o, map_pure, fixed_pure, avg_pure, put_put]
    refine u _ _ _ ⟨_, congrArg (·, _) (put_put ..).symm, fun z e => ?_, ?_⟩
    · simp only [stamp] at e ⊢
      split_ifs at e ⊢
      exacts [rfl, flag z e]
    · refine (put_self ..).symm ▸ ⟨rfl, ⟨h', rfl, m⟩, fun z e => ?_⟩
      simp only [stamp] at e
      split_ifs at e with c
      · obtain ⟨j, rfl⟩ := c; exact List.take_left' (hμ ▸ Proof.Hops.Core.length_muOf ..)
      · exact no _ z e
  | tell τ' r μ d h f =>
    cases n; rw [h] at alike
    cases a <;> try exact alike.elim
    obtain ⟨rfl, m, named⟩ := alike
    simp only [tagged, ghost, answers, serve_tell _ _ _ _ h f, serve_tell _ _ _ _ e' f, fixed_map, Proof.Hops.Core.avg_map,
      stamped, put_put]
    refine tells_le C G k m r set (u _ _ _ ⟨.over, congrArg (·, _) (put_put ..).symm, flag, ?_⟩) fun v e e' p =>
      u _ _ _ ⟨.told μ e', congrArg (·, _) (put_put ..).symm, flag, ?_⟩
    · exact (put_self ..).symm ▸ trivial
    · exact (put_self ..).symm ▸ ⟨rfl, p, named⟩
  | close x μ d h =>
    cases n; rw [h] at alike
    cases a <;> try exact alike.elim
    obtain ⟨rfl, m, named⟩ := alike
    rename_i d'
    have r' : ¬ Released x d' := muted m
    simp only [tagged, ghost, answers, serve_close _ _ _ _ h, serve_close _ _ _ _ e', fixed_map, Proof.Hops.Core.avg_map, stamped]
    by_cases r : Released x d
    · refine ((avg_le_avg fun v _ => (dead _ _ ⟨?_, fun d e => ?_, fun z e => ?_⟩).le).trans (avg_const ..).le).trans zero_le
      · exact (put_self ..).trans_ne nofun
      · cases (put_self t x.τ .over).symm.trans e
      · rw [named z e]
        show μ ∈ if Released x d then μ :: t.freed else t.freed
        rw [if_pos r]; exact List.mem_cons_self
    · rw [show (marked C k).closes x d set = (marked C k).closes x d' set from unlocked_shut C _ set r r' (by
        obtain ⟨h', rfl, m, -⟩ := m; simpa only [Option.isSome_map] using congrArg Option.isSome m)]
      refine avg_le_avg fun v _ => u _ _ _ ⟨.over, congrArg (·, _) ?_, flag, (put_self ..).symm ▸ trivial⟩
      show closedAt _ _ _ (Released x d') = (closedAt _ _ _ (Released x d)).put _ _
      simp only [closedAt, r, r', if_false, Tries.put, update_idem]
  | refused y h =>
    have h' : Refused C (t.put τ a) y := by
      rcases y with x | _ | _ | x <;> cases n <;> simp only [Refused, Ready, e'] at h ⊢
      · rintro b ⟨-, rfl, -⟩; revert alike; cases t.stage x.τ <;> exact id
      · rintro d rfl; revert alike h; cases t.stage _ <;> first | exact fun _ a => a | exact fun h _ => h _ rfl
      · rintro μ d rfl; revert alike h; cases t.stage _ <;> first | exact fun _ a => a.elim | exact fun h _ => h _ _ rfl
      · rintro μ d rfl; revert alike h; cases t.stage _ <;> first | exact fun _ a => a | exact fun h _ => h _ _ rfl
    have same {t : Tries PlainBlock Try} {w} (h : Refused C t y) : tags G k ((t, set), w) (.use y) = w := by
      rcases y with _ | ⟨τ', _, _⟩ | _ | _ <;> try rfl
      cases c : t.stage τ' <;> simp only [stamped, c]
      exact (h _ c).elim
    simp only [tagged, ghost, answers, serve_refused _ _ _ _ h, serve_refused _ _ _ _ h', fixed_pure, Proof.Hops.Core.avg_map,
      avg_pure, same h, same h']
    exact u _ _ _ ⟨a, rfl, flag, alike⟩
theorem twins_le (p : Caller) : ∀ s s', Twins τ s s' →
    val (tagged C G k) (hit G k τ true) p s ≤ val (tagged C G k) (hit G k τ false) p s' := by
  induction p with
  | ret o =>
    rintro s ⟨_, w⟩ ⟨a, rfl, flag, -⟩
    rw [val_ret, val_ret]; exact event_mono G k fun z e => ⟨flag z e.1, e.2⟩
  | draw q f ih => intro s s' h; rw [val_draw, val_draw]; exact avg_le_avg fun b _ => ih b s s' h
  | ask x f ih =>
    intro s s' h
    rw [val_ask, val_ask]
    by_cases n : about x = some τ
    exacts [twins_on C G k τ x n h (fun r => ih r) fun r => hit_dead C G k τ (f r), twins_off C G k τ x n h fun r => ih r]

/-! ## One attempt -/
theorem avg_fix {x b} (s : Full) (h : Ready C x s.1.1 b) (F) : avg (tagged C G k (.use (.fix x)) s) F =
    avg (Rejection.coin most) fun d => avg gateKeys fun gk => avg values fun o =>
      avg (after k.1 gk (pickOf (seen G s.1.2) o) fun c => outcome k.2 d b x.k c x.dev (x.shift k.1 gk)) fun r =>
        F (some r.1, (fixedAt s.1.1 x { τ := x.τ, gk := gk, values := o, held := r.2, written := d }, s.1.2), s.2) := by
  obtain ⟨⟨t, set⟩, w⟩ := s
  have e : (marked C k).fixes x b set = sample (Rejection.coin most) >>= fun d =>
    (fun r => (r.1, { r.2 with written := d })) <$> (shooting C (outcome k.2 d) k.1).fixes x b set := rfl
  simp only [tagged, ghost, answers, serve_fix _ _ _ _ h, e, fixed_bind, fixed_map, fixed_sample, fixed_fixes,
    Proof.Hops.Core.avg_map, avg_bind', stamped]
theorem after_le (smooth : Proof.Sign.Smooth k.1.A) (x : Fix) (b gk p) {F F' : Vec 6 Fq × Option Held → ℝ≥0∞}
    (h : ∀ w a a', Mute a a' → F (w, a) ≤ F' (w, a')) :
    avg (after k.1 gk p fun c => outcome k.2 true b x.k c x.dev (x.shift k.1 gk)) F ≤
      .ofReal phi * .ofReal phi * avg (after k.1 gk p fun c => outcome k.2 false b x.k c x.dev (x.shift k.1 gk)) F' := by
  have one : 1 ≤ ENNReal.ofReal phi * .ofReal phi :=
    one_le_mul_of_one_le_of_one_le (ENNReal.one_le_ofReal.2 one_le_phi) (ENNReal.one_le_ofReal.2 one_le_phi)
  have mute (c l Z) : Mute (some (heldOf c (l, Z))) (some (heldOf c (l, none))) := ⟨rfl, fun _ e _ => by cases e; rfl⟩
  have law_pure {α : Type} (a : α) : (pure a : PMF α) = PMF.pure a := rfl
  unfold after
  cases p with
  | none =>
    simp only [Option.elim, Proof.Hops.Core.avg_map]
    exact (avg_le_avg fun w _ => h w none none ⟨rfl, nofun⟩).trans (le_mul_of_one_le_left' one)
  | some c =>
    simp only [Option.elim, outcome, if_true, Bool.false_eq_true, if_false, kept, avg_bind', Proof.Hops.Core.avg_map, shown]
    rw [← avg_mul]
    refine avg_le_avg fun l _ => (avg_le_avg fun acc _ => ?_).trans (avg_const ..).le
    cases acc
    · simp only [Rejection.outcome, Bool.false_eq_true, if_false, law_pure, avg_pure]
      exact (avg_le_avg fun w _ => h w _ _ (mute ..)).trans (le_mul_of_one_le_left' one)
    · simp only [Rejection.outcome, if_true, Proof.Hops.Core.avg_map, law_pure, avg_pure]
      refine (avg_le_avg fun Z _ => (h _ _ _ (mute c l (some Z))).trans_eq ?_).trans
        (avg_accepted smooth x.wide _ (scale c.2 k.1.t - wMask k.1.wMatrix gk) fun w => F' (w, some (heldOf c (l, none))))
      rw [sub_add]
theorem hit_le (smooth : Proof.Sign.Smooth k.1.A) (p : Caller) : ∀ s : Full, s.1.1.stage τ = .new → (∀ z, s.2 z ≠ some (τ, true)) →
    val (tagged C G k) (hit G k τ true) p s ≤ LastMessage.End.odds * val (tagged C G k) (hit G k τ false) p s := by
  induction p with
  | ret o => intro s _ h; rw [val_ret, hit, event_zero G k fun z u => h z u.1]; exact zero_le
  | draw q f ih => intro s n h; rw [val_draw, val_draw, ← avg_mul]; exact avg_le_avg fun b _ => ih b s n h
  | ask x f ih =>
    intro s n h
    rw [val_ask, val_ask]
    by_cases hx : ∃ y b, x = .use (.fix y) ∧ y.τ = τ ∧ Ready C y s.1.1 b
    swap
    · rw [← avg_mul]
      refine avg_le_avg fun r hr => ?_
      obtain ⟨⟨-, -, m⟩, e⟩ := tagged_moves C G k τ x s r hr
      refine ih r.1 r.2 ((m.resolve_right fun m => m.elim hx fun m => m.1 n).trans n) fun z u => ?_
      exact (tags_new G k τ s x z (e ▸ u)).elim (h z) fun ⟨_, d, c, _⟩ => by rw [n] at c; cases c
    obtain ⟨y, b, rfl, rfl, ready⟩ := hx
    have a := most_pos; have a' := most_lt
    have coin (F) : avg (Rejection.coin most) F = _ := avg_coin a.le a'.le F
    rw [avg_fix C G k s ready, avg_fix C G k s ready, coin, coin]
    have zero {α : Type} {p : PMF α} {F : α → ℝ≥0∞} (h : ∀ a, F a ≤ 0) : avg p F ≤ 0 :=
      (avg_le_avg fun a _ => h a).trans (avg_const ..).le
    refine weigh ?_ (zero fun gk => zero fun o => zero fun r => ?_)
    swap
    · refine (hit_dead C G k y.τ (f (some r.1)) _ ?_).le
      refine ⟨(put_self ..).trans_ne nofun, fun d e => ?_, fun z e => (h z e).elim⟩
      cases (put_self s.1.1 y.τ _).symm.trans e; rfl
    rw [← avg_mul]
    refine avg_le_avg fun gk _ => ?_
    rw [← avg_mul]
    refine avg_le_avg fun o _ => after_le k smooth y b gk _ fun w q q' m => twins_le C G k y.τ _ _ _
      ⟨.fixed { τ := y.τ, gk := gk, values := o, held := q', written := false }, congrArg (·, _) ?_, fun z e => (h z e).elim, ?_⟩
    · simp only [fixedAt, Tries.put, update_idem]
    · exact (put_self s.1.1 y.τ _).symm ▸ ⟨⟨q', rfl, m⟩, fun _ z e => (h z e).elim⟩

/-! ## All attempts -/
def strip (s : Full) : Board × (Bytes → Bool) := (s.1, fun z => (s.2 z).any (·.2))
theorem last_split (o) (s : Full) : anywhere G k o s.1 ≤ ∑' τ, hit G k τ true o s + unwritten G k o (strip s) := by
  rw [anywhere, event]
  split_ifs with w
  swap; · exact zero_le
  obtain ⟨f, rfl, valid, n, new⟩ := w
  rcases e : s.2 (LastMessage.End.point (seen G s.1.2) k.1.pk f) with _ | ⟨τ, _ | _⟩
  · exact le_add_left (if_pos ⟨f, rfl, valid, n, by simp only [strip, e]; rfl⟩).ge
  · exact le_add_left (if_pos ⟨f, rfl, valid, n, by simp only [strip, e]; rfl⟩).ge
  · exact le_add_right (le_trans (by exact (if_pos ⟨f, rfl, valid, n, e, new⟩).ge) (ENNReal.le_tsum τ))
theorem hits_le (o) (s : Full) : ∑' τ, hit G k τ false o s ≤ unwritten G k o (strip s) := by
  by_cases w : ∃ τ, hit G k τ false o s ≠ 0
  swap; · simp only [not_not.1 fun n => w ⟨_, n⟩, tsum_zero, zero_le]
  obtain ⟨τ, w⟩ := w
  obtain ⟨f, rfl, valid, n, own, l⟩ : Won _ _ _ _ o := by_contra fun c => w (if_neg c)
  have one (τ') (ne : τ' ≠ τ) : hit G k τ' false (some f) s = 0 :=
    if_neg fun ⟨_, e', u⟩ => by cases e'; exact ne (Prod.mk.inj (Option.some.inj (u.2.2.1.symm.trans own))).1
  rw [tsum_eq_single τ one]
  exact event_mono G k fun z e => by simp only [strip, e.1]; rfl
theorem twin : Twin := fun C G k p fine => by
  have a := most_pos; have a' := most_lt; have ph := phi_nonneg
  have e := val_proj (h := answers C G k (marked C k)) (h' := tagged C G k) Prod.fst
    (fun x s => by rw [tagged, ghost, PMF.map_comp]; exact (PMF.map_id _).symm) (anywhere G k) p (outset, fun _ => none)
  have e' := val_proj (h := ghost C G k fun _ b => b) (h' := tagged C G k) strip (fun x s => by
    rw [tagged, ghost, ghost, PMF.map_comp]
    refine congrArg (PMF.map · _) (funext fun r => congrArg (fun w => (r.1, r.2, w)) (funext fun z => ?_))
    rcases x with _ | _ | _ | ⟨τ, msg, W⟩ | _ | _ <;> try rfl
    cases c : s.1.1.stage τ <;> simp only [stamped, strip, c]
    unfold stamp; split_ifs <;> rfl) (unwritten G k) p (outset, fun _ => none)
  refine e.trans_le (le_of_le_of_eq ?_ (congrArg _ e'.symm))
  refine (avg_le_avg fun r _ => last_split G k r.1 r.2).trans ?_
  rw [unseen, ENNReal.ofReal_add zero_le_one (div_nonneg (by positivity) (by linarith)), ENNReal.ofReal_one, add_mul, one_mul,
    add_comm, avg_add, avg_tsum]
  refine add_le_add ((ENNReal.tsum_le_tsum fun τ => hit_le C G k τ fine.1.1 p _ rfl fun _ e => by cases e).trans ?_) le_rfl
  rw [ENNReal.tsum_mul_left]
  exact mul_le_mul_right ((avg_tsum ..).symm.trans_le (avg_le_avg fun r _ => hits_le G k _ _)) _
end Graupel.Flat.Signer.End
