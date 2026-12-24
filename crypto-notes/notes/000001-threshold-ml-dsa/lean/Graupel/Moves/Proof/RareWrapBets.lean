import Graupel.Moves.Proof.RareLook
import Graupel.Moves.Proof.RareSane
/-! # A capsule on fresh coins falls into a set that was fixed before -/
noncomputable section
namespace Graupel.Reshare.Moves.Rare.Wrap
open Classical Finset Common Common.Hop
open Function hiding eval
open scoped ENNReal
variable {E : Evaluator} {L : Line} {kem : Kem} {α : Type}

/-- The name of the key and the input that give the coins of a capsule, and their point. -/
abbrev Source (L : Line) (kem : Kem) := Label L kem.CT × Number × Seed × Number × Digest
abbrev Source.input (a : Source L kem) : PrfIn kem.CT := .capsule a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2
abbrev Source.spot (a : Source L kem) : Spot L kem.CT := cell a.1 a.input
/-- The source, the coins that give a bad capsule, and whether the capsule is bad. -/
abbrev Bet (L : Line) (kem : Kem) := Source L kem × Set Key × Prop
/-- The key is hidden and these coins were not read. -/
def Unread (v : Vault L kem) (a : Source L kem) : Prop := v.Hidden a.1 ∧ ∀ k, .used a.1 k a.input true ∉ v.log
variable (F : Prims E L kem.CT) (Bad : List (Mark L kem.CT) → Seat L → kem.CT × Key → Prop)
/-- One bet for each capsule on fresh coins for an honest machine. -/
def placed (s : St L kem) (x : Door L kem) (s' : St L kem) : List (Bet L kem) := match x with
  | .key a _ (.send r me fresh k tid d) => (s.1.label a (coinAt a me)).elim [] fun h =>
      if Unread s.1 (h, me, fresh, k, tid) ∧ d ∉ s.1.fallen then
        [((h, me, fresh, k, tid), {u | Bad s.2 d (kem.encaps (s.1.keys d) u)}, ∃ y ∈ (s'.1.ring a).sent r k, Bad s.2 d y)] else []
  | _ => []
def ghost (γ : List (Bet L kem)) (s : St L kem) (x : Door L kem) (_ : x.Reply) (s' : St L kem) : List (Bet L kem) := placed Bad s x s' ++ γ
/-- The mark is a bad capsule for an honest machine. -/
def Made (t : List (Mark L kem.CT)) (e : Mark L kem.CT) : Prop := ∃ c k a d, e = .event (.wrapped c k a d true) ∧ Bad t d (c, k)
variable {F Bad} {g : Table L kem} {s s' : St L kem} {x : Door L kem} {b : Bet L kem}
theorem mem_placed (m : b ∈ placed Bad s x s') : ∃ a ek r d, x = .key a ek (.send r b.1.2.1 b.1.2.2.1 b.1.2.2.2.1 b.1.2.2.2.2 d) ∧
    s.1.label a (coinAt a b.1.2.1) = some b.1.1 ∧ Unread s.1 b.1 ∧ d ∉ s.1.fallen ∧ b.2.1 = {u | Bad s.2 d (kem.encaps (s.1.keys d) u)} ∧
    (b.2.2 ↔ ∃ y ∈ (s'.1.ring a).sent r b.1.2.2.2.1, Bad s.2 d y) ∧ ∀ s'', ∃ p, placed Bad s x s'' = [(b.1, b.2.1, p)] := by
  unfold placed at m
  split at m
  · rename_i a ek r me fresh k tid d
    cases z : s.1.label a (coinAt a me) <;> simp only [z, Option.elim] at m
    · cases m
    split at m
    · rename_i o
      obtain rfl := List.mem_singleton.1 m
      exact ⟨a, ek, r, d, rfl, z, o.1, o.2, rfl, Iff.rfl, fun _ => ⟨_, by simp only [placed, z, Option.elim, if_pos o]; rfl⟩⟩
    · cases m
  · cases m
theorem fallen_sub {w : Caps L kem} {v : Vault L kem} : v.fallen ⊆ (turn F g w x v).2.fallen := by
  rcases x with ⟨a, ek, x⟩ | _ | _ | _ | _
  · cases x <;> try exact Subset.rfl
    simp only [turn, Vault.after]; split <;> exact Subset.rfl
  · exact Subset.rfl
  · exact subset_insert ..
  all_goals exact Subset.rfl
theorem Unread.back {a : Source L kem} (u : Unread (step F g x s).2.1 a) : Unread s.1 a :=
  ⟨⟨fun z => u.1.1 (fallen_sub z), fun z => u.1.2 (fallen_sub z)⟩, fun k m => u.2 k ((turn_log ..).symm ▸ List.mem_append_right _ m)⟩
theorem sent_send {a ek r me fresh k tid d} : ((step F g (.key a ek (.send r me fresh k tid d)) s).2.1.ring a).sent r k =
    some (capsule g .own s.1 a ek me fresh k tid d) := by simp [step, turn, Vault.after, ringed, put]
theorem capsule_shut {v : Vault L kem} {a ek me fresh k tid d h} (z : v.label a (coinAt a me) = some h) (o : v.Hidden h) (n : d ∉ v.fallen) :
    capsule g .own v a ek me fresh k tid d = kem.encaps (v.keys d) (g (cell h (.capsule me fresh k tid))) := by
  simp only [capsule, look, peek, aim_shut z o, if_neg n]
  rcases h with _ | ⟨⟨_, _⟩, _⟩ | _ | _ | _ <;> rfl
/-- With the coins of the source a drawn anew, a bad capsule on them is foretold by the run that has the old coins. -/
theorem foretold (g : Table L kem) (a : Source L kem) (y : Key) {ρ} {p : Prog (Visit L kem) Visit.Reply α} (t : Meek ρ p) (s : St L kem) :
    walk (looked (track F (ghost Bad) (update g a.spot y))) (fun t => ind (∃ b ∈ t.2, b.1 = a ∧ b.2.2)) p (s, []) ≤
      walk (looked (track F (ghost Bad) g)) (fun t => (t.2.map fun b => if b.1 = a then ind (y ∈ b.2.1) else 0).sum) p (s, []) := by
  have dead {ρ t t'} (d : ¬ Unread t.1.1 a ∧ ¬ ∃ b ∈ t.2, b.1 = a ∧ b.2.2) : Above α (track F (ghost Bad) (update g a.spot y)) (track F (ghost Bad) g)
      (fun t => ind (∃ b ∈ t.2, b.1 = a ∧ b.2.2)) (fun t => (t.2.map fun b => if b.1 = a then ind (y ∈ b.2.1) else 0).sum) ρ t t' :=
    .dead (fun _ t => ¬ Unread t.1.1 a ∧ ¬ ∃ b ∈ t.2, b.1 = a ∧ b.2.2) (fun _ _ d => ind_neg d.2) (fun _ x t _ d => ⟨fun u => d.1 u.back,
      fun ⟨b, m, e, z⟩ => (List.mem_append.1 m).elim (fun m => by
        obtain ⟨_, _, _, _, -, -, u, -⟩ := mem_placed m; exact d.1 (e ▸ u)) fun m => d.2 ⟨b, m, e, z⟩⟩) d
  refine look_sim (fun _ t t' => t = t' ∧ ¬ ∃ b ∈ t.2, b.1 = a ∧ b.2.2) (fun _ _ _ r => (ind_neg r.2).trans_le zero_le) ?_ ?_ t ⟨rfl, by simp⟩
  · rintro ρ k x t _ ⟨rfl, n⟩
    exact (Classical.em (t.1.1.Hidden a.1)).imp (ask_update (y := a.input) · y) fun u => dead ⟨fun z => u z.1, n⟩
  rintro ρ x ⟨⟨v, l⟩, γ⟩ _ - ⟨rfl, n⟩
  by_cases hit : ∃ b ∈ (track F (ghost Bad) (update g a.spot y) x ((v, l), γ)).2.2, b.1 = a ∧ b.2.2
  · obtain ⟨b, m, e, z⟩ := hit
    obtain ⟨c, ek, r, d, rfl, i, u, o, j, j', k⟩ := mem_placed ((List.mem_append.1 m).resolve_right fun m => n ⟨b, m, e, z⟩)
    obtain ⟨y', i', bad⟩ := j'.1 z
    rw [sent_send, capsule_shut i u.1 o] at i'
    cases i'
    subst e
    refine .inr (.won (fun _ => ind_le_one _) (fun t => ∃ p, (b.1, b.2.1, p) ∈ t.2) (fun t ⟨p, m⟩ => ?_)
      (fun _ _ ⟨p, m⟩ => ⟨p, List.mem_append_right _ m⟩) ?_)
    · refine le_trans ?_ (List.single_le_sum (fun _ _ => zero_le) _ (List.mem_map_of_mem m))
      rw [if_pos rfl, ind_pos]; rw [j]; simpa using bad
    · obtain ⟨p, k⟩ := k (step F g _ (v, l)).2
      exact ⟨p, List.mem_append_left _ (k ▸ List.mem_singleton_self _)⟩
  by_cases u : Unread (step F (update g a.spot y) x (v, l)).2.1 a
  · have := step_update (F := F) (g := update g a.spot y) (l := l) (x := x) (y := a.input) u.back.1 id
      (fun k m => u.2 k ((turn_log ..).symm ▸ List.mem_append_left _ m)) (g a.spot)
    rw [update_idem, update_eq_self] at this
    have e : track F (ghost Bad) (update g a.spot y) x ((v, l), γ) = track F (ghost Bad) g x ((v, l), γ) := by simp only [track, this]
    exact .inl ⟨by rw [e], by rw [e], hit⟩
  · exact .inr (dead ⟨u, hit⟩)

/-! ## The bound -/
variable {κ : Pairs L kem} {Q : ℕ} {ρ : Room L}
theorem coin_shut {v : Vault L kem} {a} (me) (o : a ∉ v.fallen) : ∃ h, v.label a (coinAt a me) = some h ∧ v.Hidden h := by
  unfold coinAt; split
  · exact ⟨.coin a _, by simp only [Vault.label, if_true]; rfl, o, o⟩
  · exact ⟨.hk a, rfl, o, o⟩
theorem wrapped_added {c k a d u} (m : .event (.wrapped c k a d u) ∈ added F g x s) : ∃ a ek r me fresh k tid d, x = .key a ek (.send r me fresh k tid d) := by
  simp only [added, List.mem_append, List.mem_map, Mark.event.injEq, exists_eq_right] at m
  rcases x with ⟨a, ek, x⟩ | _ | ⟨a, _⟩ | _ | _
  · rcases m with (m | m) | m
    · rcases x with _ | ⟨_, _, _ | _ | _, _⟩ | _ | _ | _ | _ | _ | _ <;> simp only [noted] at m <;> (try split at m) <;> simp at m
    · rw [news_key, List.mem_append, List.mem_flatMap] at m
      rcases m with m | ⟨r, -, m⟩
      · cases x <;> first | exact ⟨_, _, _, _, _, _, _, _, rfl⟩ | simp [closing] at m
      · rcases mem_marks m with ⟨z, -⟩ | ⟨_, -, ⟨z, -⟩ | ⟨z, -⟩⟩ <;> cases z
    · simp only [warned, List.mem_append] at m
      rcases m with m | m <;> split at m <;> simp at m
  all_goals simp only [noted, news, warned] at m
  · simp at m
  · cases z : s.1.origin a <;> simp [z] at m
  all_goals simp at m
/-- A first bad capsule is a bet that was met. -/
theorem covered (stable : ∀ b l d y, (∀ e ∈ b, (∀ c k a d u, e ≠ .event (.wrapped c k a d u)) ∧ ∀ a c, e ≠ .opened a c) → Bad (b ++ l) d y → Bad l d y)
    {γ} (a : Sane κ Q ρ s) (o : ρ.Lets x) (i : Leads s.2 (Made Bad) → ∃ b ∈ γ, b.2.2) (f : Leads (step F g x s).2.2 (Made Bad)) :
    ∃ b ∈ placed Bad s x (step F g x s).2 ++ γ, b.2.2 := by
  rcases ever_append.1 f with f | ⟨p, e, t, z, ⟨c, k, a'', d', rfl, bad⟩, calm⟩
  · obtain ⟨b, m, z⟩ := i f; exact ⟨b, List.mem_append_right _ m, z⟩
  obtain ⟨a', ek, r, me, fresh, j, tid, d, rfl⟩ := wrapped_added (F := F) (g := g) (x := x) (s := s) (z ▸ List.mem_append_right p List.mem_cons_self)
  obtain ⟨h, lab, hid⟩ := coin_shut me (mt (a.fallen _).1 o.1)
  simp only [added, noted, news, logged, trace, marks_shut lab hid (x := .capsule me fresh j tid) id, List.nil_append, List.map_cons,
    List.map_nil, List.cons_append] at z
  have w (e) (m : e ∈ warned s.2 s.1 (.key a' ek (.send r me fresh j tid d))) : e = .aimed a' r me j tid d ∨ e = .odd := by
    simp only [warned, List.mem_append, List.mem_singleton] at m
    exact m.imp id fun m => by split at m <;> simp at m; exact m
  rcases p with _ | ⟨_, p⟩
  swap
  · have := List.mem_append_right p (List.mem_cons_self (a := Mark.event (.wrapped c k a'' d' true)) (l := t))
    rw [List.cons_append] at z
    rw [← (List.cons.inj z).2] at this
    rcases List.mem_cons.1 this with m | m
    · cases m
    · rcases w _ m with m | m <;> cases m
  simp only [List.nil_append, List.cons.injEq, Mark.event.injEq, Event.wrapped.injEq, decide_eq_true_eq] at z
  obtain ⟨⟨rfl, rfl, rfl, rfl, n⟩, rfl⟩ := z
  have fresh' (k) (m : .used h k (.capsule me fresh j tid) true ∈ s.1.log) : False := by
    have m := List.mem_append_right (warned s.2 s.1 (.key a' ek (.send r me fresh j tid d))) (a.mem.2 m)
    refine calm.head (.inr (.inr ⟨h, _, _, .inl ⟨rfl, rfl, rfl⟩, ?_⟩))
    by_cases e : k = keyAt (s.1.ring a') (coinAt a' me)
    · exact .inr (.inr (.inr (.inr (.inl ⟨trivial, _, m, .inl ⟨rfl, e, rfl⟩⟩))))
    · exact .inr (.inr (.inl ⟨k, e, _, _, m, .inl ⟨rfl, rfl, rfl⟩⟩))
  simp only [placed, lab, Option.elim]
  rw [if_pos ⟨⟨hid, fresh'⟩, n⟩]
  refine ⟨_, List.mem_cons_self, _, sent_send, stable _ _ _ _ (fun e m => ?_) bad⟩
  rcases List.mem_cons.1 m with rfl | m
  · exact ⟨nofun, nofun⟩
  · rcases w _ m with rfl | rfl <;> exact ⟨nofun, nofun⟩
/-- The chance of the bad coins. -/
def weight (b : Bet L kem) : ℝ≥0∞ := mean (unif Key) fun u => ind (u ∈ b.2.1)
theorem tsum_bets (γ : List (Bet L kem)) : ∑' x : Early L ⊕ Spot L kem.CT,
    (γ.map fun b => if x = .inr b.1.spot then weight b else 0).sum = (γ.map weight).sum := by
  induction γ with
  | nil => simp
  | cons b γ ih => simp only [List.map_cons, List.sum_cons, ENNReal.tsum_add, ih, tsum_ite_eq]
theorem mean_inst {β : Type} {i i' : Fintype β} [Nonempty β] (φ) : mean (@unif β i _) φ = mean (@unif β i' _) φ := by
  rw [Subsingleton.elim i i']
/-- **The bound.** If a capsule for d on uniform coins is bad with chance at most ω d + ω₀, then the first rare event is a bad
capsule with chance at most the sum over all capsules. -/
theorem bound (stable : ∀ b l d y, (∀ e ∈ b, (∀ c k a d u, e ≠ .event (.wrapped c k a d u)) ∧ ∀ a c, e ≠ .opened a c) → Bad (b ++ l) d y → Bad l d y)
    (I : Room L → St L kem → Prop) (ω : Seat L → ℝ≥0∞) (ω₀ : ℝ≥0∞) {q m n} (i₀ : ∀ f, I (.first L q m n) (start κ f, []))
    (keep : ∀ g ρ x s, Sane κ (q + 128 * m) ρ s → ρ.Lets x → I ρ s → I (ρ.next x) (step F g x s).2)
    (small : ∀ ρ s d, I ρ s → mean (unif Key) (fun u => ind (Bad s.2 d (kem.encaps (publics κ d) u))) ≤ ω d + ω₀)
    {p : Prog (Visit L kem) Visit.Reply α} (t : Meek (.first L q m n) p) :
    mean (unif (Early L → Key)) (fun f => run Spot.law (looking (booked F)) p (start κ f, []) fun s => ind (Leads s.2 (Made Bad))) ≤
      ∑ s, (Room.first L q m n).cap s * ω s + (256 * ∑ r, n r : ℕ) * ω₀ := by
  have nd := noDraw_looking (noDraw_tracked F (ghost Bad))
  have mid := bets (ν := Spot.law) (p := p) (p' := p) (ι := Early L) (K := Key) nd nd (fun f => ((start κ f, []), [])) (fun f => ((start κ f, []), []))
    (fun x t => ind (∃ b ∈ t.2, x = .inr b.1.spot ∧ b.2.2)) fun x t => (t.2.map fun b => if x = .inr b.1.spot then weight b else 0).sum
  refine le_trans (mean_mono _ fun f _ => run_le (noDraw_looking (noDraw_booked F)) nd fun g => ?_) ((mean_inst _).trans_le
    ((mid (fun f g i => ?_) fun f g z => ?_).trans (mean_le _ fun f _ => run_le_const nd fun g => ?_)))
  · rw [ev_looking, ev_looking, ev_booked, ev_tracked]
    refine (look_track F (ghost Bad) g _ p ((start κ f, []), [])).trans_le (look_inv (fun ρ t => Sane κ (q + 128 * m) ρ t.1 ∧
      (Leads t.1.2 (Made Bad) → ∃ b ∈ t.2, b.2.2)) (fun ρ t i => ?_) (fun ρ x t o i => ⟨i.1.step F g o, covered stable i.1 o i.2⟩) t
      ⟨.start .., fun f => absurd f ever_nil⟩)
    by_cases z : Leads t.1.2 (Made Bad)
    · obtain ⟨b, m, z⟩ := i.2 z
      exact (ind_le_one _).trans (le_trans (by exact (ind_pos ⟨b, m, rfl, z⟩).ge) (ENNReal.le_tsum (Sum.inr b.1.spot)))
    · exact (ind_neg z).trans_le zero_le
  · exact (mean_le _ fun y _ => walk_le 0 (fun t => (ind_neg (by simp)).le) ..).trans zero_le
  · by_cases o : ∃ a : Source L kem, z = a.spot
    swap; · exact (mean_le _ fun y _ => walk_le 0 (fun t => (ind_neg fun ⟨b, _, e, _⟩ => o ⟨b.1, Sum.inr.inj e⟩).le) ..).trans zero_le
    obtain ⟨a, rfl⟩ := o
    have inj (b : Bet L kem) : (Sum.inr a.spot : Early L ⊕ _) = .inr b.1.spot ↔ b.1 = a :=
      ⟨fun e => by obtain ⟨⟨_, _, _, _, _⟩, _⟩ := b; obtain ⟨_, _, _, _, _⟩ := a; cases e; rfl, fun e => e ▸ rfl⟩
    simp only [ev_looking, ev_tracked, inj]
    refine (mean_mono _ fun y _ => foretold g a y t _).trans ((mean_walk ..).trans_le (walk_mono (fun t => le_of_eq ?_) ..))
    induction t.2 with
    | nil => exact mean_const ..
    | cons b γ ih =>
      simp only [List.map_cons, List.sum_cons, mean_add, ih]
      refine congrArg (· + _) ?_
      split; exacts [rfl, mean_const ..]
  · simp only [ev_looking, ev_tracked, tsum_bets]
    refine look_bound (fun ρ t => Sane κ (q + 128 * m) ρ t.1 ∧ I ρ t.1 ∧ (t.2.map weight).sum + (∑ s, ρ.cap s * ω s + ρ.n * ω₀) ≤
      ∑ s, (Room.first L q m n).cap s * ω s + (256 * ∑ r, n r : ℕ) * ω₀) (fun _ _ i => le_self_add.trans i.2.2)
      (fun ρ x t o i => ⟨i.1.step F g o, keep g ρ x _ i.1 o i.2.1, le_trans ?_ i.2.2⟩) t ⟨.start .., i₀ f, by simp [Room.first]⟩
    have c (s) : (ρ.cap s : ℝ≥0∞) = (ρ.next x).cap s + (x.toward s).toNat := by
      exact_mod_cast (Nat.sub_add_cancel (o.2.2.2.2 s)).symm
    have c' : (ρ.n : ℝ≥0∞) = (ρ.next x).n + x.sends.toNat := by exact_mod_cast (Nat.sub_add_cancel o.2.2.2.1).symm
    have w : ((placed Bad t.1 x (step F g x t.1).2).map weight).sum ≤ ∑ s, (x.toward s).toNat * ω s + x.sends.toNat * ω₀ := by
      rcases z : placed Bad t.1 x (step F g x t.1).2 with _ | ⟨b, _⟩
      · exact zero_le
      obtain ⟨a, ek, r, d, rfl, -, -, -, j, -, k⟩ := mem_placed (z ▸ List.mem_cons_self)
      obtain ⟨_, k⟩ := k (step F g _ t.1).2
      rw [← z, k]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, weight, j, i.1.keys, Set.mem_setOf_eq]
      refine (small ρ _ d i.2.1).trans (add_le_add (le_trans ?_ (single_le_sum (fun _ _ => zero_le) (mem_univ d))) ?_) <;>
        simp [Door.toward, Door.sends]
    simp only [track, ghost, List.map_append, List.sum_append, c, c', add_mul, sum_add_distrib]
    refine (add_le_add_left (add_le_add_left w _) _).trans_eq (by ring)
end Graupel.Reshare.Moves.Rare.Wrap
