import MoulinCores.Proof.Engine.Early.InStepSim
import MoulinCores.Proof.Engine.Early.Plan

/-! # The counts of sent rounds against the record -/
noncomputable section
namespace MoulinCores.Run.InStep
open Common Finset Function Classical SeedEngine SeedEngine.Setting Frame Over Unread LateLeft
variable [Draws] {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} (X : F.Rules C C')
/-- Batch `n` has the record `b` under `rid`, which `j` has joined. -/
def At (s : F.Front) (a : Abs (F.setting C C')) (j : p.Party) (n : ℕ) (rid : F.Dg) (b : Lite (F.setting C C')) : Prop :=
  ∃ o, s.orders[n]? = some o ∧ a.file rid = some b ∧ b.x = .inl o ∧ b.priv j
structure Inv (S : (F.setting C C').Sim) (k : Steps p) (s : F.Front) (a : Abs (F.setting C C')) (T : Tab (ZV F C C')) : Prop where
  sync : Sync S a
  names : ∀ rid b, a.file rid = some b → T (.inl (.inl (.name b.x))) = some rid ∧ X.profile.parse b.x = some b.req
  salts : s.salts = a.count
  fresh : ∀ j m n, s.runs j m = some n → m ≤ a.count j ∧ (m = a.count j → a.salt j = none)
  link : ∀ j m n, s.runs j m = some n → ∃ rid b, At s a j n rid b ∧ ∀ rid' c, pos (S.runs j m) = some (rid', c) → rid' = rid ∧ k j n ≤ c
  once : ∀ j m m' n, s.runs j m = some n → s.runs j m' = some n → m = m'
  sent : ∀ j n, 0 < k j n → ∃ rid b, At s a j n rid b ∧ (∀ r, 1 ≤ r → r ≤ k j n → r ≤ b.req.prog.depth + 1 → b.given j r) ∧ min (k j n - 1) b.req.prog.span ≤ b.stage
variable {X} {S S' : (F.setting C C').Sim} {k k' : Steps p} {s s' : F.Front} {a a' : Abs (F.setting C C')} {T T' : Tab (ZV F C C')}
theorem At.mono {j n rid b} (h : At s a j n rid b) (o : ∀ (n : ℕ) o, s.orders[n]? = some o → s'.orders[n]? = some o) (m : Mono a a') :
    ∃ b', At s' a' j n rid b' ∧ b'.req = b.req ∧ b.stage ≤ b'.stage ∧ ∀ j r, b.given j r → b'.given j r := by
  obtain ⟨u, e, f, x, q⟩ := h
  obtain ⟨b', f', x', q', p', z⟩ := m _ b f
  exact ⟨b', ⟨u, o _ _ e, f', x'.trans x, p' j q⟩, q', z⟩
theorem Inv.sent' (h : Inv X S k s a T) (o : ∀ (n : ℕ) o, s.orders[n]? = some o → s'.orders[n]? = some o) (m : Mono a a') (j n) (z : 0 < k j n) :
    ∃ rid b, At s' a' j n rid b ∧ (∀ r, 1 ≤ r → r ≤ k j n → r ≤ b.req.prog.depth + 1 → b.given j r) ∧ min (k j n - 1) b.req.prog.span ≤ b.stage := by
  obtain ⟨rid, b, A, g, d⟩ := h.sent j n z
  obtain ⟨b', A', q, st, g'⟩ := A.mono o m
  exact ⟨rid, b', A', fun r x y w => g' j r (g r x y (q ▸ w)), (q ▸ d).trans st⟩
theorem Inv.one (h : Inv X S k s a T) {rid rid' b b'} (e : a.file rid = some b) (e' : a.file rid' = some b') (x : b.x = b'.x) : rid = rid' :=
  Option.some.inj ((h.names rid b e).1.symm.trans (x ▸ (h.names rid' b' e').1))
theorem Inv.fixed {f} (h : Inv X S k s (abs f) T) {y} (r : s.Ready C k y) : s.Fixed f y := by
  obtain ⟨o, e, pr, sz, l, hl, lt⟩ := r
  have one : 1 ≤ o.sends := Nat.le_add_left ..
  have req {rid b} (f' : (abs f).file rid = some b) (x : b.x = .inl o) : b.req = o.request (X.layout o) := by
    have := (h.names rid b f').2
    rw [x] at this
    simp only [Rules.profile] at this
    split_ifs at this
    exact (Option.some.inj this).symm
  have dp := Depth.sends (X.layout o) pr
  obtain ⟨rid, b, ⟨o', e', f', x, -⟩, g, d⟩ := h.sent l y.1 (by omega)
  obtain rfl := Option.some.inj (e.symm.trans e')
  obtain ⟨B, hB, rfl⟩ := Option.map_eq_some_iff.1 f'
  refine ⟨o, rid, B, e, hB, x, pr, sz, le_trans ?_ d, l, hl, ?_⟩
  · rw [req f' x]
    exact le_min (by omega) (dp.trans (Nat.le_add_right ..))
  · exact g _ one lt.le (by rw [req f' x]; exact dp.trans (Nat.le_succ _))
theorem Inv.calm (h : Inv X S k s a T) (o : s'.orders = s.orders) (r : s'.runs = s.runs) (c : s'.salts = s.salts) (g : Grows T T') : Inv X S k s' a T' :=
  ⟨h.sync, fun rid b e => ⟨g _ _ (h.names rid b e).1, (h.names rid b e).2⟩, c.trans h.salts, r ▸ h.fresh, by unfold At; rw [o, r]; exact h.link, r ▸ h.once,
    by unfold At; rw [o]; exact h.sent⟩
theorem Inv.sim (h : Inv X S k s a T) (t : S'.tracks = S.tracks) (r : S'.runs = S.runs) : Inv X S' k s a T :=
  { h with sync := ⟨t ▸ h.sync.stage, t ▸ h.sync.macs, r ▸ h.sync.runs⟩, link := r ▸ h.link }
theorem Inv.after {i n sent} (h : Inv X S k s a T) (e : After i n S a sent S' a') (g : Grows T T') (y : sent → k' = s.took k i n) (z : ¬ sent → k' = k) :
    Inv X S' k' s a' T' := by
  have m := e.ext.mono
  have base : ∀ j m' n', s.runs j m' = some n' → ∃ rid b, At s a' j n' rid b ∧ ∀ rid' c, pos (S.runs j m') = some (rid', c) → rid' = rid ∧ k j n' ≤ c := fun j m' n' r => by
    obtain ⟨rid, b, A, w⟩ := h.link j m' n' r
    obtain ⟨b', A', -⟩ := A.mono (fun _ _ => id) m
    exact ⟨rid, b', A', w⟩
  have same (j m' n') (r : s.runs j m' = some n') (c : ¬ (j = i ∧ m' = n)) : k' j n' = k j n' := by
    by_cases q : sent
    · rw [y q, Front.took]
      rcases w : s.runs i n with _ | n₀
      · rfl
      · exact others_put (G := F.setting C C') k i n₀ _ j n' fun ⟨u, v⟩ => c ⟨u, h.once j _ _ _ r (by rw [u, v]; exact w)⟩
    · rw [z q]
  refine ⟨e.sync, fun rid b f => ?_, h.salts.trans e.ext.count.symm, by rw [e.ext.count, e.ext.salt]; exact h.fresh, fun j m' n' r => ?_, h.once, fun j n' pos' => ?_⟩
  · rcases w : a.file rid with _ | b₀
    · cases (e.ext.old rid w).symm.trans f
    · obtain ⟨b', f', x, q, -⟩ := m rid b₀ w
      cases f.symm.trans f'
      rw [x, q]; exact ⟨g _ _ (h.names rid b₀ w).1, (h.names rid b₀ w).2⟩
  · obtain ⟨rid, b, A, w⟩ := base j m' n' r
    refine ⟨rid, b, A, fun rid' c u => ?_⟩
    by_cases d : j = i ∧ m' = n
    · obtain ⟨rfl, rfl⟩ := d
      by_cases q : sent
      · obtain ⟨rid₀, c₀, u₀, u₁⟩ := e.sent' q
        cases u.symm.trans u₁
        refine ⟨(w _ _ u₀).1, ?_⟩
        rw [y q, Front.took, r]
        simpa using (w _ _ u₀).2
      · rw [z q]
        rcases e.stop q with v | v
        exacts [w _ _ (v ▸ u), nomatch v.symm.trans u]
    · rw [same j m' n' r d]; exact w _ _ (e.others j m' d ▸ u)
  · by_cases d : k' j n' = k j n'
    · rw [d] at pos' ⊢; exact h.sent' (fun _ _ => id) m j n' pos'
    · have q : sent := by_contra fun q => d (by rw [z q])
      rw [y q, Front.took] at d ⊢
      rcases w : s.runs i n with _ | n₀ <;> rw [w] at d
      · exact (d rfl).elim
      obtain ⟨rfl, rfl⟩ : j = i ∧ n' = n₀ := by_contra fun c => d (others_put (G := F.setting C C') k i n₀ _ j n' c)
      obtain ⟨rid, b, A, v⟩ := base j n n' w
      obtain ⟨rid₀, c₀, u₀, u₁⟩ := e.sent' q
      obtain ⟨rfl, le⟩ := v _ _ u₀
      obtain ⟨b', f', -, gv, st⟩ := (e.sync.runs j n).pos u₁
      cases f'.symm.trans A.choose_spec.2.1
      refine ⟨_, b, A, fun r x y w => gv r x (by simp at y; omega) w, le_trans (min_le_min_right _ (by simp; omega)) st⟩
theorem Inv.salt (h : Inv X S k s a T) (j) (g : Grows T T') : Inv X S k s { a with salt := update a.salt j none } T' :=
  { h.calm rfl rfl rfl g with
    sync := ⟨h.sync.stage, h.sync.macs, fun j m => (h.sync.runs j m).mono (Mono.refl a) rfl⟩
    fresh := fun l m n e => ⟨(h.fresh l m n e).1, fun c => by
      by_cases d : l = j
      · subst d; simp
      · exact (update_of_ne d ..).trans ((h.fresh l m n e).2 c)⟩ }
theorem Inv.draw (h : Inv X S k s a T) (j g) (gr : Grows T T') : Inv X S k { s with salts := update s.salts j (s.salts j + 1) }
    { a with count := update a.count j (a.count j + 1), salt := update a.salt j (some g) } T' :=
  { h.calm rfl rfl rfl gr with
    sync := ⟨h.sync.stage, h.sync.macs, fun j m => (h.sync.runs j m).mono (Mono.refl a) rfl⟩
    salts := by dsimp only; rw [h.salts]
    fresh := fun l m n e => by
      have := h.fresh l m n e
      by_cases d : l = j
      · subst d; simp only [update_self]; exact ⟨by omega, by omega⟩
      · simpa only [update_of_ne d] using this }
/-- A start that is taken. A signer's join lists the request as batch `n`. -/
theorem Inv.start {j rid o b} (h : Inv X S k s a T) (g : Grows T T') (t : T' (.inl (.inl (.name (.inl o)))) = some rid) (sa : a.salt j ≠ none)
    (new : ∀ b₀, a.file rid = some b₀ → b₀.x = .inl o ∧ ¬ b₀.priv j) (x : b.x = .inl o) (q : X.profile.parse b.x = some b.req) (pr : b.priv j)
    (fl : a'.file = update a.file rid (some b)) (m : Mono a a') (ct : a'.count = a.count) (sl : a'.salt = update a.salt j none)
    (sy : Sync S' a') (ot : Others' (G := F.setting C C') j (a.count j) S.runs S'.runs) (ps : pos (S'.runs j (a.count j)) = some (rid, 0))
    (c : s'.salts = s.salts) (od : ∀ (n : ℕ) o, s.orders[n]? = some o → s'.orders[n]? = some o)
    (r : s'.runs = s.runs ∨ ∃ n : ℕ, s'.orders[n]? = some o ∧ s'.runs = put (G := F.setting C C') s.runs j (a.count j) (some n)) : Inv X S' k s' a' T' := by
  have none' (n) : s.runs j (a.count j) ≠ some n := fun e => sa ((h.fresh _ _ _ e).2 rfl)
  have no {n : ℕ} {rid' b'} (e : s'.orders[n]? = some o) (A : At s a j n rid' b') : False := by
    obtain ⟨o', e', f, x', p'⟩ := A
    obtain rfl := Option.some.inj (e.symm.trans (od _ _ e'))
    have := g _ _ (h.names _ _ f).1
    rw [x', t] at this
    cases this
    exact (new _ f).2 p'
  have old (l m' n) (e : s'.runs l m' = some n) : (¬ (l = j ∧ m' = a.count j) ∧ s.runs l m' = some n) ∨ (l = j ∧ m' = a.count j ∧ s'.orders[n]? = some o) := by
    by_cases d : l = j ∧ m' = a.count j
    · obtain ⟨rfl, rfl⟩ := d
      rcases r with r | ⟨n', u, r⟩ <;> rw [r] at e
      · exact (none' n e).elim
      · rw [put_self] at e; cases e; exact .inr ⟨rfl, rfl, u⟩
    · rcases r with r | ⟨n', u, r⟩ <;> rw [r] at e
      exacts [.inl ⟨d, e⟩, .inl ⟨d, (others_put _ _ _ _ _ _ d).symm.trans e⟩]
  refine ⟨sy, fun rid' b' f => ?_, c.trans (h.salts.trans ct.symm), fun l m' n e => ?_, fun l m' n e => ?_, fun l m₁ m₂ n e₁ e₂ => ?_, h.sent' od m⟩
  · rw [fl] at f
    by_cases d : rid' = rid
    · subst d; rw [update_self] at f; cases f; exact ⟨x ▸ t, q⟩
    · rw [update_of_ne d] at f; exact ⟨g _ _ (h.names _ _ f).1, (h.names _ _ f).2⟩
  · rw [ct, sl]
    rcases old l m' n e with ⟨-, e⟩ | ⟨rfl, rfl, -⟩
    · exact (h.salt j g).fresh l m' n e
    · exact ⟨le_rfl, fun _ => update_self ..⟩
  · rcases old l m' n e with ⟨d, e⟩ | ⟨rfl, rfl, u⟩
    · obtain ⟨rid', b', A, w⟩ := h.link l m' n e
      obtain ⟨b'', A', -⟩ := A.mono od m
      exact ⟨rid', b'', A', fun _ _ u => w _ _ (ot l m' d ▸ u)⟩
    · refine ⟨rid, b, ⟨o, u, by rw [fl, update_self], x, pr⟩, fun _ _ v => ?_⟩
      cases ps.symm.trans v
      exact ⟨rfl, not_lt.1 fun z => by obtain ⟨_, _, A, _⟩ := h.sent _ _ z; exact no u A⟩
  · rcases old l m₁ n e₁ with ⟨-, e₁⟩ | ⟨rfl, rfl, u⟩ <;> rcases old _ m₂ n e₂ with ⟨-, e₂⟩ | ⟨d, rfl, u'⟩
    · exact h.once _ _ _ _ e₁ e₂
    · subst d; obtain ⟨_, _, A, _⟩ := h.link _ _ _ e₁; exact (no u' A).elim
    · obtain ⟨_, _, A, _⟩ := h.link _ _ _ e₂; exact (no u A).elim
    · rfl

/-! ## The functionality has these effects -/
theorem abs_note (f : (F.setting C C').Func) (rid B) : abs (f.note rid B) = { abs f with file := update (abs f).file rid (some (lite B)) } := by
  simp only [abs, Func.note]
  congr 1
  funext r
  by_cases h : r = rid
  · subst h; simp
  · simp [update_of_ne h]
theorem abs_eq {f g : (F.setting C C').Func} {rid B t} (e : g.records = update f.records rid (some B)) (s : g.stand = t) (c : g.count = f.count) (d : g.salt = f.salt) :
    abs g = { abs f with stand := t, file := update (abs f).file rid (some (lite B)) } := by
  have := congrArg (·.file) (abs_note f rid B)
  simp only [abs, e, s, c, d] at this ⊢
  exact congrArg (Abs.mk _ · _ _) this
theorem file_same {a : Abs (F.setting C C')} {rid b} (e : a.file rid = some b) : update a.file rid (some b) = a.file := by rw [← e, update_eq_self]
theorem eff_judge (i n o) (f : (F.setting C C').Func) : Leaves (fun r => Eff (.judge i n o) (abs f) (abs r.2)) (adversary X.matching (.judge i n o) f) := by
  have key {g : (F.setting C C').Func} {rid B B'} (hB : f.records rid = some B) (e : g.records = update f.records rid (some B')) (l : lite B' = lite B)
      (s : Others' i n f.stand g.stand) (c : g.count = f.count) (d : g.salt = f.salt) : ∃ t, Others' i n f.stand t ∧ abs g = { abs f with stand := t } :=
    ⟨_, s, (abs_eq e rfl c d).trans (by rw [l, file_same (a := abs f) (congrArg (Option.map lite) hB)])⟩
  show ∃ t, Others' i n f.stand t ∧ abs _ = _
  dsimp only
  split
  · split
    · rename_i B hB
      split
      · split_ifs
        · apply key hB <;> first | rfl | exact others_put _ _ _ _
        · exact ⟨_, others_put _ _ _ _, rfl⟩
      · exact ⟨_, others_put _ _ _ _, rfl⟩
    · exact ⟨_, others_put _ _ _ _, rfl⟩
  any_goals exact ⟨_, others_put _ _ _ _, rfl⟩
  exact ⟨_, fun _ _ _ => rfl, rfl⟩
theorem eff_adv (z) (f : (F.setting C C').Func) : Leaves (fun r => Eff z (abs f) (abs r.2)) (adv X z (ready f z)) := by
  have back {rid b} (e : (abs f).file rid = some b) : ∃ B, f.records rid = some B ∧ lite B = b := Option.map_eq_some_iff.1 e
  cases z with
  | hash z => exact leaves_map (leaves_all _ fun _ => rfl)
  | fix | points => rfl
  | «show» => exact leaves_map (leaves_all _ fun _ => rfl)
  | go i n =>
    intro rid b t e J
    obtain ⟨B, hB, rfl⟩ := back e
    have t : f.stand i n = _ := t
    simp only [ready, t, hB, if_pos (show B.Joined from J)]; rfl
  | name rid e =>
    intro b e J st
    obtain ⟨B, hB, rfl⟩ := back e
    simp only [ready, hB, if_pos (show B.Joined ∧ B.stage < B.req.prog.span from ⟨J, st⟩), abs_note]; rfl
  | spoil rid =>
    show abs _ = _
    simp only [ready]
    split
    · rename_i B hB
      split_ifs
      · rw [abs_note]; exact congrArg (fun y => ({ abs f with file := y } : Abs _)) (file_same (congrArg (Option.map lite) hB))
      · rfl
    · rfl
  | enter i n e o =>
    by_cases h : ∃ rid r b, (abs f).stand i n = .going rid r ∧ (abs f).file rid = some b ∧ b.priv i ∧ i ∈ b.req.prog.preparers
    swap
    · exact leaves_all _ fun _ rid r b t e q w => (h ⟨rid, r, b, t, e, q, w⟩).elim
    obtain ⟨rid, r, b, t, e', q, w⟩ := h
    obtain ⟨B, hB, rfl⟩ := back e'
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 q
    have t' : f.stand i n = _ := t
    have w : i ∈ B.req.prog.preparers := w
    simp only [adv, adversary, ready, t', put_self, hB, hx, w, true_and]
    split_ifs with z
    · refine leaves_map (leaves_all _ fun u rid' r' b' t₂ e₂ _ _ => ?_)
      cases t.symm.trans t₂; cases e'.symm.trans e₂
      rw [if_pos (by exact z)]
      refine (abs_eq (f := f) (by rfl) (by rfl) (by rfl) (by rfl)).trans ?_
      simp only [lite, Record.enter]
      refine congrArg (fun g => Abs.mk _ (update _ rid (some (Lite.mk _ _ _ _ g))) _ _) (funext₂ fun j s => ?_)
      by_cases c : j = i ∧ s = r
      · obtain ⟨rfl, rfl⟩ := c; simp [put_self]
      · rw [others_put _ _ _ _ _ _ c]; simp [c]
    · intro rid' r' b' t₂ e₂ _ _
      cases t.symm.trans t₂; cases e'.symm.trans e₂
      rw [if_neg (by exact z)]; rfl
  | judge i n o =>
    have fit : abs (fitted f i n) = abs f := by unfold fitted; split <;> rfl
    rw [← fit]
    exact leaves_map (eff_judge i n o _)

end MoulinCores.Run.InStep
