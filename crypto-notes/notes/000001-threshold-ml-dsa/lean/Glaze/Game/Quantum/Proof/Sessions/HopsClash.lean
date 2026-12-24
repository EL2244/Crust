import Glaze.Game.Quantum.Proof.Sessions.HopsDesks
/-! # Equal commitments and contents among honest calls -/
noncomputable section
namespace Glaze.Game.Quantum.Sessions.Desks
open Common hiding Vec box
open Common.Hop Function Classical
open Common.Hop.Moment (rest chance_box)
open scoped ENNReal
variable {Γ : Setting} {Q Z σ : Type} {R : Q → Type} {V : Z → Type}

/-! ## A box with a log -/
/-- The host with a log of the watched calls that it makes for messages. -/
def logging (o : Q → Bool) (watch : Z → Bool) (h : (x : Q) → σ → Prog Z V (R x × σ)) (x : Q) (u : σ × Seen V) : Prog Z V (R x × σ × Seen V) :=
  if o x then (fun r => (r.1, r.2, u.2)) <$> h x u.1 else (fun r => (r.1.1, r.1.2, r.2)) <$> (h x u.1).serve (logger watch) u.2
section
variable (ν : (z : Z) → PMF (V z)) (s : σ) (h : (x : Q) → σ → Prog Z V (R x × σ)) (o : Q → Bool) (watch : Z → Bool) (B : Caller R)
theorem lazy_test {β : Type} (p : Prog Z V β) (E : β → Bool) :
    lazy ν (E <$> p) (fun _ => none) true = mean (lazy ν p fun _ => none) fun r => ind (E r) := by
  rw [lazy_map, map_true]; exact congrArg _ (funext fun r => by cases E r <;> simp [indB])
theorem chance_logging (fin : Bool → σ → Seen V → Prop) : ((box ν s h fun _ => True).logged o watch fin).chance B =
    (mean (lazy ν ((B ()).serve (logging o watch h) (s, [])) fun _ => none) fun r => ind (fin r.1 r.2.1 r.2.2)).toReal := by
  have := lazy_test ν ((B ()).serve (logging o watch h) (s, [])) fun r => decide (fin r.1 r.2.1 r.2.2)
  simp only [decide_eq_true_eq] at this
  have e : (fun x (u : σ × Seen V) => if o x then (fun r => (r.1, r.2, u.2)) <$> raise (lower (h x u.1))
      else (fun r => (r.1.1, r.1.2, r.2)) <$> (raise (lower (h x u.1))).serve (logger watch) u.2) = logging o watch h := by
    simp only [raise_lower]; rfl
  refine (chance_on ..).trans (congrArg ENNReal.toReal (Eq.trans ?_ this))
  rw [← e]
  show lazy ν ((B ()).serve _ (s, []) >>= fun r => pure (decide (fin (r.1 && @decide True (propDecidable _)) r.2.1 r.2.2))) _ true = _
  simp only [decide_true, Bool.and_true]
  rfl
theorem le_logging {T : Type} (mark : (z : Z) → V z → T) : (box ν s h fun _ => True).chance B ≤
    (won ν (logging o watch h) (fun u => Apart mark u.2) (B ()) (s, [])).toReal +
      ((box ν s h fun _ => True).logged o watch fun _ _ l => ¬ Apart mark l).chance B := by
  refine ((collides _ _ _ _ (box ν s h fun _ => True) o watch B).1.symm.trans (chance_logging ..)).trans_le ?_
  refine le_of_le_of_eq ?_ (congrArg (_ + ·) (chance_logging ν s h o watch B fun _ _ l => ¬ Apart mark l).symm)
  have e : won ν (logging o watch h) (fun u => Apart mark u.2) (B ()) (s, []) =
      mean (lazy ν ((B ()).serve (logging o watch h) (s, [])) fun _ => none) fun r => ind (r.1 ∧ Apart mark r.2.2) := by
    refine (lazy_test ν ((B ()).serve (logging o watch h) (s, [])) fun r => r.1 && decide (Apart mark r.2.2)).trans ?_
    simp only [Bool.and_eq_true, decide_eq_true_eq]
  rw [e]
  refine toReal_le_add (mean_ind_ne_top _ _) (mean_ind_ne_top _ _) ((mean_ind_mono _ fun r _ b => ?_).trans (mean_ind_or_le ..))
  by_cases u : Apart mark r.2.2
  exacts [.inl ⟨b, u⟩, .inr u]
end

/-! ## The collision bound -/
variable {U : Finset (Party Γ.ρ)}
/-- Cells that hold a commitment or a content, and that digest. -/
def Cel.watched : Cel U → Bool | sown .. | own _ | content _ => true | _ => false
def Cel.mark : (z : Cel U) → z.Ans → Dig | sown .., y | own _, y => y.1 | content _, y => y | mask .., _ | veil .., _ | seed _, _ => 0
/-- The cell that a typed call reads when the seeds in t are shown, and how its answer is read. -/
def aim (t : Set (Site Γ × B32)) : (z : Ora Γ) → (y : Cel U) × (y.Ans → z.Ans)
  | .padCommit id i b sd => if ((id, b, i), sd) ∈ t then ⟨.own (spot (id, b, i)), (·.1)⟩ else ⟨.sown (id, b, i) sd, (·.1)⟩
  | .cellPad id i b sd k => if ((id, b, i), sd) ∈ t then ⟨.own (spot (id, b, i)), (·.2 k)⟩ else ⟨.sown (id, b, i) sd, (·.2 k)⟩
  | z => ⟨cellOf z, partOf z⟩
theorem serve_typed (t : Set (Site Γ × B32)) (z : Ora Γ) :
    (typed z : On U _).serve showing t = .ask (aim t z).1 fun v => .ret ((aim t z).2 v, t) := by
  rw [typed, sent, serve_map, serve_call]
  rcases z with ⟨id, i, b, sd⟩ | ⟨id, i, b, sd, k⟩ | _ | _
  iterate 2
    by_cases m : ((id, b, i), sd) ∈ t
    · rw [aim, if_pos m]; simp only [cellOf, showing, if_pos m]; rfl
    · rw [aim, if_neg m]; simp only [cellOf, showing, if_neg m]; rfl
  all_goals rfl
theorem digest_rare (d : Dig) : mean (Common.unif Dig) (fun y => ind (y = d)) ≤ .ofReal (1 / 2 ^ 512) := by
  rw [mean_ind_eq, unif_apply, card_Dig, one_div, ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow zero_le_two,
    ENNReal.ofReal_ofNat]
theorem spread_mark : Spread (box Cel.law ∅ (host₃ U) fun _ => True) Cel.watched Cel.mark (1 / 2 ^ 512) := by
  intro (z : Cel U) z' y' w _ _
  have crop (d : Dig) : (Common.unif (Crop Γ)).toOuterMeasure {y | y.1 = d} ≤ .ofReal (1 / 2 ^ 512) := by
    rw [← mean_ind, mean_unif_prod]; simpa only [mean_const] using digest_rare d
  cases z
  case sown | own => exact crop _
  case content => exact (mean_ind _ _).ge.trans (digest_rare _)
  all_goals exact absurd w (by simp [Cel.watched])
theorem calls_host₃ (x : Desk Γ) (t) (hx : ¬ x.isAsk) : Law.Calls Cel.watched (host₃ U x t) x.cost := by
  cases x
  case ask => exact absurd rfl hx
  case look z => rw [host₃, base, serve_typed]; exact ⟨Bool.toNat_le _, fun _ => trivial⟩
  case pair i l ct n => rw [host₃, base]; split_ifs; exacts [⟨le_rfl, fun _ => trivial⟩, trivial]
  case list => trivial
  all_goals exact ⟨le_rfl, fun _ => trivial⟩
theorem collide_le {D : Caller (Desk.Ans (Γ := Γ))} {v : Gains} {w : ℕ} (b : v.Bounds Desk.isAsk D) (c : Sess.Costs Desk.cost (D ()) w) :
    ((box Cel.law ∅ (host₃ U) fun _ => True).logged Desk.isAsk Cel.watched fun _ _ l => ¬ Apart Cel.mark l).chance D ≤
      v.collide 1 w (1 / 2 ^ 512) := by
  refine (((collides _ _ _ _ _ _ _ D).2 v 1 w (fun x t hx => ?_) b).1 _ _ _ (by positivity) spread_mark).1
    (own_priced ⟨_, rfl⟩ (fun x t hx => ?_) (fun _ _ => trivial) c)
  · cases x
    case ask z =>
      refine ⟨.ask (.inr (aim t z).1) fun v => .ret ((aim t z).2 v), ?_, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
      exact congrArg lower (serve_typed t z)
    all_goals exact absurd hx (by simp [Desk.isAsk])
  · have := calls_via (k := 1) (c' := onSide Cel.watched) (calls_host₃ (U := U) x t hx) (R' := Two Nothing Cel.Ans)
      (r := fun z => call (R := Two Nothing Cel.Ans) (.inr z)) fun z => ⟨by simp, fun _ => trivial⟩
    rwa [one_mul] at this

/-! ## Flags in place of the log -/
def textOf (c : Text Γ) : Mine Γ := .content c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2
variable (g : (z : Cel U) → z.Ans)
/-- The shown seeds and the log on one side, and the state of the fourth desk on the other. -/
structure Logged (S : Set (Site Γ)) (u : Set (Site Γ × B32) × Seen (Cel.Ans (U := U))) (s : Late Γ) : Prop where
  small : ∀ a ∈ S, site (spot a) = a
  sealed : ∀ a ∈ S, s.sealed a = some (g (.seed (spot a)), g (.own (spot a)))
  fresh : ∀ a ∉ S, s.sealed a = none
  shown : ∀ a sd, (a, sd) ∈ u.1 ↔ a ∈ s.shown ∧ g (.seed (spot a)) = sd
  sub : s.shown ⊆ S
  own : ∀ a ∈ S, ⟨.own (spot a), g _⟩ ∈ u.2
  seen : ∀ e ∈ s.seen, ∃ c, e = (textOf c, g (.content c)) ∧ ⟨.content c, g _⟩ ∈ u.2
  bad : s.bad → ¬ Apart Cel.mark u.2
variable {g} {S : Set (Site Γ)} {t : Set (Site Γ × B32)} {l l' : Seen (Cel.Ans (U := U))} {s : Late Γ}
theorem Logged.grow (r : Logged g S (t, l) s) (m : ∀ e ∈ l, e ∈ l') : Logged g S (t, l') s :=
  ⟨r.small, r.sealed, r.fresh, r.shown, r.sub, fun a h => m _ (r.own a h), fun e h => let ⟨c, u, v⟩ := r.seen e h; ⟨c, u, m _ v⟩,
    fun h u => r.bad h fun a ha b hb => u a (m a ha) b (m b hb)⟩
theorem Logged.under (r : Logged g S (t, l) s) (a : Site Γ) (sd : B32) :
    s.under a sd = if (a, sd) ∈ t then some (g (.seed (spot a)), g (.own (spot a))) else none := by
  have := r.shown a sd
  by_cases m : a ∈ s.shown
  · simp only [Late.under, r.sealed a (r.sub m), Option.filter_some, this, decide_eq_true_eq]
  · simp [Late.under, this, m]
theorem Logged.read (r : Logged g S (t, l) s) (z : Ora Γ) : fixed g (readBy typed s z) = .pure ((aim t z).2 (g (aim t z).1)) := by
  rcases z with ⟨id, i, b, sd⟩ | ⟨id, i, b, sd, k⟩ | _ | _
  iterate 2
    by_cases m : ((id, b, i), sd) ∈ t
    · rw [aim, readBy, r.under, if_pos m, if_pos m]; rfl
    · rw [aim, readBy, r.under, if_neg m, if_neg m]; rfl
  all_goals rfl
theorem Logged.look (r : Logged g S (t, l) s) (z : Ora Γ) :
    Logged g S (t, if (aim (U := U) t z).1.watched then ⟨(aim t z).1, g _⟩ :: l else l) (s.looked z ((aim t z).2 (g (aim t z).1))) := by
  have r' := r.grow (l' := if (aim (U := U) t z).1.watched then ⟨(aim t z).1, g _⟩ :: l else l) fun e h => by split_ifs <;> simp [h]
  rcases z with ⟨id, i, b, sd⟩ | ⟨id, i, b, sd, k⟩ | ⟨id, tag, b, mu, cms, sums⟩ | _
  · by_cases m : ((id, b, i), sd) ∈ t
    · rwa [Late.looked, if_pos (c := s.under _ _ ≠ none) (by simp [r.under, m])]
    · rw [Late.looked, if_neg (c := s.under _ _ ≠ none) (by simp [r.under, m])]
      rw [aim, if_neg m] at r' ⊢
      refine ⟨r'.small, r'.sealed, r'.fresh, r'.shown, r'.sub, r'.own, r'.seen, fun h u => h.elim (r'.bad · u) fun ⟨x, hx, e⟩ => ?_⟩
      have a : (id, b, i) ∈ S := by_contra fun n => by simp [r.fresh _ n] at hx
      obtain rfl : (g (.seed _), g (.own _)) = x := Option.some.inj ((r.sealed _ a).symm.trans hx)
      exact absurd (u _ (r'.own _ a) ⟨.sown (id, b, i) sd, g _⟩ List.mem_cons_self e) (by simp)
  · exact r'
  · refine ⟨r'.small, r'.sealed, r'.fresh, r'.shown, r'.sub, r'.own, fun e h => ?_, fun h u => h.elim (r'.bad · u) fun ⟨z', n, h⟩ => ?_⟩
    · exact h.elim (fun h => ⟨(id, tag, b, mu, cms, sums), h, List.mem_cons_self⟩) (r'.seen e)
    · obtain ⟨c, e, m⟩ := r'.seen _ h
      obtain ⟨rfl, e'⟩ := Prod.mk.inj e
      obtain rfl := Cel.content.inj (u _ m ⟨.content (id, tag, b, mu, cms, sums), g _⟩ List.mem_cons_self e'.symm)
      exact n rfl
  · exact r'
theorem Logged.step (x : Desk Γ) (ok : Allowed S x) (r : Logged g S (t, l) s) : Lock (Logged g (next S x))
    (fixed g (logging Desk.isAsk Cel.watched (host₃ U) x (t, l))) (fixed g (host₄ U x s)) := by
  cases x
  case ask z =>
    rw [logging, if_pos (show (Desk.ask z).isAsk from rfl), host₃, base, serve_typed, host₄, lateHost, fixed_map g _ (readBy ..), r.read, PMF.pure_map]
    · exact .pure r
    all_goals simp
  case look z =>
    rw [logging, if_neg (by simp [Desk.isAsk]), host₃, base, serve_typed, host₄, lateHost, fixed_map g _ (readBy ..), r.read, PMF.pure_map]
    · exact .pure (r.look z)
    all_goals simp
  case «seal» a =>
    have r' := r.grow (l' := ⟨.own (spot a), g _⟩ :: l) fun e h => by simp [h]
    refine Lock.pure (P := Logged g (insert a S)) (s := (t, ⟨.own (spot a), g _⟩ :: l))
      (t := { s with sealed := update s.sealed a (some (g (.seed (spot a)), g (.own (spot a)))) }) ⟨fun a' h => ?_, fun a' h => ?_, fun a' h => ?_, r'.shown,
      fun a' h => .inr (r.sub h), fun a' h => ?_, r'.seen, r'.bad⟩
    · exact h.elim (fun e => e ▸ site_spot ok.2) (r.small a')
    · by_cases e : a' = a
      · subst e; exact update_self ..
      · exact (update_of_ne e ..).trans (r.sealed a' (h.resolve_left e))
    · exact (update_of_ne (fun e => h (.inl e)) ..).trans (r.fresh a' fun m => h (.inr m))
    · exact h.elim (fun e => e ▸ List.mem_cons_self) (r'.own a')
  case «open» a =>
    have e : fixed g (host₄ U (.open a) s) = .pure (g (.seed (spot a)), { s with shown := insert a s.shown, bad := s.bad ∨ s.sealed a = none }) := by
      rw [host₄, lateHost, r.sealed a ok]
      · rfl
      all_goals simp
    rw [e]
    refine Lock.pure (s := (insert (site (spot a), g (.seed (spot a))) t, l)) ⟨r.small, r.sealed, r.fresh, fun a' sd => ?_,
      Set.insert_subset ok r.sub, r.own, r.seen, fun h => h.elim r.bad fun h => by simp [r.sealed a ok] at h⟩
    have := r.shown a' sd
    simp only [r.small a ok, Set.mem_insert_iff, Prod.mk.injEq, this]
    exact ⟨fun h => h.elim (fun ⟨e, e'⟩ => ⟨.inl e, e ▸ e'.symm⟩) fun h => ⟨.inr h.1, h.2⟩,
      fun ⟨h, e⟩ => h.elim (fun h => .inl ⟨h, h ▸ e.symm⟩) fun h => .inr ⟨h, e⟩⟩
  case pair i j ct n =>
    rw [logging, if_neg (by simp [Desk.isAsk]), host₃, host₄, base]
    split_ifs <;> exact .pure r
  case list a cm =>
    refine Lock.pure (s := (t, l)) (t := if s.sealed a = none then { s with listed := insert (a, cm) s.listed } else s) ?_
    split_ifs
    exacts [⟨r.small, r.sealed, r.fresh, r.shown, r.sub, r.own, r.seen, r.bad⟩, r]

theorem clash_le (U : Finset (Party Γ.ρ)) (D : Caller (Desk.Ans (Γ := Γ))) (v : Gains) (w : ℕ) (b : v.Bounds Desk.isAsk D)
    (c : Sess.Costs Desk.cost (D ()) w) (o : Orderly (D ()) ∅) : desk₃ U D ≤ desk₄ U D + v.collide 1 w (1 / 2 ^ 512) := by
  refine (le_logging Cel.law ∅ (host₃ U) Desk.isAsk Cel.watched D Cel.mark).trans' (chance_box ..).ge |>.trans
    (add_le_add (ENNReal.toReal_mono won_ne_top ?_) (collide_le b c))
  refine (averages_won ..).le' (averages_won ..) fun g => ordered (Logged g) (fun S u s r a h => r.bad h a)
    (fun S x u s ok r => Logged.step x ok r) _ ∅ _ _ o ⟨by simp, by simp, fun _ _ => rfl, ?_, ?_, by simp, ?_, False.elim⟩
  exacts [fun _ _ => ⟨False.elim, fun h => h.1⟩, le_rfl, fun _ h => h.elim]
end Glaze.Game.Quantum.Sessions.Desks
