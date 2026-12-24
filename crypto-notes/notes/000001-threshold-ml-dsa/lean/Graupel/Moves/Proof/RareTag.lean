import Graupel.Moves.Proof.RareLook
import Graupel.Moves.Proof.RareReads
/-! # A tag that passes under a hidden key and was not sent

A second run answers each test of such a tag with no, and notes the tested value. It does not depend on the value of the
tag until the tag is sent or the key is shown. -/
noncomputable section
namespace Graupel.Reshare.Moves.Rare
open Classical Finset Common Common.Hop
open Function hiding eval
open scoped ENNReal
variable {E : Evaluator} {L : Line} {kem : Kem} (F : Prims E L kem.CT)

/-- A tested value, with the name of the key and the input of the tag. -/
abbrev Tried (L : Line) (kem : Kem) := Label L kem.CT × TagIn × Key
/-- The test of a tag under a hidden key that was not sent. -/
def forced (s : St L kem) : Door L kem → Option (Tried L kem)
  | .key a _ (.test ref y t) => ((s.1.shut a ref).filter fun h => .told h y ∉ s.2).map (·, y, t)
  | _ => none
/-- The reply, with no for such a test. -/
def muted (s : St L kem) : (x : Door L kem) → x.Reply → x.Reply
  | .key a ek (.test ref y t), r => if (forced s (.key a ek (.test ref y t))).isSome then false else r
  | _, r => r
/-- The host of the second run. -/
def denying : Host L kem (St L kem × List (Tried L kem)) := fun x t =>
  (fun r => (muted t.1 x r.1, r.2, (forced t.1 x).toList ++ t.2)) <$> booked F x t.1
theorem ev_denying (g x t) : ev g (denying F) x t = (muted t.1 x (step F g x t.1).1, (step F g x t.1).2, (forced t.1 x).toList ++ t.2) := by
  simp only [ev, denying, eval_map, ← ev_booked]
variable {F} {g : Table L kem} {s : St L kem} {v : Vault L kem} {x : Door L kem} {h : Label L kem.CT} {y : TagIn}
theorem muted_none (n : forced s x = none) (r) : muted s x r = r := by
  unfold muted; split
  · rw [n]; rfl
  · rfl
theorem shut_iff {a ref} : v.shut a ref = some h ↔ v.label a (refAt ref) = some h ∧ v.Hidden h := by
  cases ref <;> simp [Vault.shut, refAt, Option.filter_eq_some_iff]
theorem forced_some {b} (e : forced s x = some b) :
    ∃ a ek ref, x = .key a ek (.test ref b.2.1 b.2.2) ∧ s.1.shut a ref = some b.1 ∧ .told b.1 b.2.1 ∉ s.2 := by
  unfold forced at e; split at e
  · obtain ⟨h, z, rfl⟩ := Option.map_eq_some_iff.1 e
    obtain ⟨z, o⟩ := Option.filter_eq_some_iff.1 z
    exact ⟨_, _, _, rfl, z, of_decide_eq_true o⟩
  · cases e
theorem mem_added {e} (a : ∀ y, e ≠ .event y) (b : e ≠ .odd) (c : ∀ s r me k tid d, e ≠ .aimed s r me k tid d) :
    e ∈ added F g x s ↔ e ∈ noted F s.1 (turn F g .own x s.1).2 x (turn F g .own x s.1).1 := by
  have : e ∉ warned s.2 s.1 x := by
    unfold warned; (repeat' split) <;> simp [b, c]
  simp [added, this, (a _).symm]
theorem told_added : .told h y ∈ added F g x s ↔ ∃ a ek ref, x = .key a ek (.tag ref y) ∧ s.1.shut a ref = some h := by
  rw [mem_added (e := .told h y) nofun nofun nofun]
  refine ⟨fun m => ?_, fun ⟨a, ek, ref, e, z⟩ => by subst e; simp [noted, z]⟩
  generalize (turn F g .own x s.1).1 = r at m
  unfold noted at m
  split at m <;> (try split at m) <;> simp at m
  obtain ⟨m, rfl⟩ := m
  exact ⟨_, _, _, rfl, m⟩
theorem passed_added : .passed h y ∈ added F g x s ↔
    ∃ a ek ref t, x = .key a ek (.test ref y t) ∧ s.1.shut a ref = some h ∧ look g s.1 a (refAt ref) (.tag y) = t := by
  rw [mem_added (e := .passed h y) nofun nofun nofun]
  refine ⟨fun m => ?_, fun ⟨a, ek, ref, t, e, z, o⟩ => by subst e; simp [noted, turn, said, z, o]⟩
  generalize e : (turn F g .own x s.1).1 = r at m
  unfold noted at m
  split at m <;> (try split at m) <;> simp at m
  obtain ⟨m, rfl⟩ := m
  exact ⟨_, _, _, _, rfl, m, of_decide_eq_true e⟩
theorem tag_news {w k} (m : .used h k (.tag y) true ∈ news F g w x v) :
    ∃ a ek ref, (x = .key a ek (.tag ref y) ∨ ∃ t, x = .key a ek (.test ref y t)) ∧ v.shut a ref = some h := by
  rcases x with ⟨a, ek, x⟩ | _ | _ | _ | _
  · rw [news_key, List.mem_append, List.mem_flatMap] at m
    rcases m with m | ⟨⟨u, k', x'⟩, m, i⟩
    · cases x <;> simp [closing] at m
    rcases mem_marks i with ⟨i, -⟩ | ⟨h', l, ⟨i, o, -⟩ | ⟨i, -⟩⟩ <;> cases i
    cases x <;> simp only [reads, readAt] at m
    case link => revert m; cases (v.ring a).sent _ _ <;> simp [half]
    case tag => cases List.mem_singleton.1 m; exact ⟨_, _, _, .inl rfl, shut_iff.2 ⟨l, o⟩⟩
    case test => cases List.mem_singleton.1 m; exact ⟨_, _, _, .inr ⟨_, rfl⟩, shut_iff.2 ⟨l, o⟩⟩
    all_goals simp at m
  · simp [news] at m
  · simp only [news] at m; revert m; cases v.origin _ <;> simp
  all_goals simp [news] at m
theorem hidden_turn {w} (o : (turn F g w x v).2.Hidden h) : v.Hidden h := by
  have : v.fallen ⊆ (turn F g w x v).2.fallen := by
    rcases x with ⟨a, ek, x⟩ | _ | _ | _ | _
    · cases x <;> simp only [turn, Vault.after] <;> (try split) <;> exact Subset.refl _
    · exact Subset.refl _
    · exact subset_insert ..
    all_goals exact Subset.refl _
  exact o.imp (mt (@this _)) (mt (@this _))

/-! ## The two runs -/
/-- The first rare event is a pass of the tag y under the name h. -/
def Hit (h : Label L kem.CT) (y : TagIn) (l : List (Mark L kem.CT)) : Prop := Leads l fun t e => e = .passed h y ∧ .told h y ∉ t
theorem hit_step (a : Hit h y (step F g x s).2.2) : Hit h y s.2 ∨ .passed h y ∈ added F g x s ∧ .told h y ∉ s.2 ∧ Still s.2 :=
  (ever_append.1 a).imp id fun ⟨_, _, b, z, ⟨e, n⟩, c⟩ =>
    ⟨by rw [z, e]; simp, fun m => n (List.mem_append_right _ m), c.suffix (List.suffix_append ..)⟩
/-- No such pass came, and none can come. -/
def Gone (h : Label L kem.CT) (y : TagIn) (s : St L kem) : Prop := ¬ Hit h y s.2 ∧ (¬ Still s.2 ∨ .told h y ∈ s.2 ∨ ¬ s.1.Hidden h)
theorem Gone.step (d : Gone h y s) : Gone h y (step F g x s).2 := by
  refine ⟨fun a => (hit_step a).elim d.1 fun ⟨m, n, c⟩ => ?_, d.2.imp (mt (·.suffix (List.suffix_append ..))) (.imp (List.mem_append_right _) (mt hidden_turn))⟩
  obtain ⟨_, _, _, _, -, z, -⟩ := passed_added.1 m
  exact d.2.elim (· c) (·.elim n (· (shut_iff.1 z).2))
theorem look_tag {a ref κ} (z : v.shut a ref = some h) : look (update g (cell h (.tag y)) κ) v a (refAt ref) (.tag y) = κ := by
  rw [look, peek, aim_shut (shut_iff.1 z).1 (shut_iff.1 z).2]
  rcases h with _ | ⟨⟨_, _⟩, _⟩ | _ | _ | _ <;> exact update_self (cell _ (.tag y)) κ g
theorem walk_tag {α : Type} {ρ} {p : Prog (Visit L kem) Visit.Reply α} (a : Meek ρ p) (κ : Key) (v : Vault L kem) :
    walk (looked (step F (update g (cell h (.tag y)) κ))) (fun s => ind (Hit h y s.2)) p (v, []) ≤
      walk (looked (ev g (denying F))) (fun t => ind ((h, y, κ) ∈ t.2)) p ((v, []), []) := by
  have dead {ρ s t} (d : Gone h y s) : Above α (step F (update g (cell h (.tag y)) κ)) (ev g (denying F)) (fun s => ind (Hit h y s.2))
      (fun t => ind ((h, y, κ) ∈ t.2)) ρ s t := .dead (fun _ => Gone h y) (fun _ _ d => ind_neg d.1) (fun _ _ _ _ d => d.step) d
  have none : ¬ Hit h y [] := ever_nil
  by_cases o : v.Hidden h
  swap; · exact dead (s := (v, [])) ⟨none, .inr (.inr o)⟩ p p a a
  refine look_sim (fun _ s t => s.1 = t.1.1 ∧ (∀ h y, .told h y ∈ s.2 ↔ .told h y ∈ t.1.2) ∧ ¬ Hit h y s.2 ∧ s.1.Hidden h ∧ .told h y ∉ s.2)
    (fun _ _ _ r => (ind_neg r.2.2.1).le.trans zero_le) ?_ ?_ a ⟨rfl, fun _ _ => .rfl, none, o, List.not_mem_nil⟩
  · rintro ρ k x ⟨v, l⟩ ⟨⟨_, l'⟩, b⟩ ⟨⟨⟩, -, -, hid, -⟩
    rw [ev_denying]; exact .inl (ask_update (y := .tag y) hid κ)
  rintro ρ x ⟨v, l⟩ ⟨⟨_, l'⟩, b⟩ - ⟨⟨⟩, same, miss, hid, quiet⟩
  have told (h' y') : .told h' y' ∈ (step F (update g (cell h (.tag y)) κ) x (v, l)).2.2 ↔ .told h' y' ∈ (step F g x (v, l')).2.2 :=
    List.mem_append.trans ((or_congr ((told_added (s := (v, l))).trans (told_added (g := g) (s := (v, l'))).symm) (same h' y')).trans List.mem_append.symm)
  rw [ev_denying]
  rcases e : forced (v, l') x with _ | ⟨h', y', t⟩
  · have tested {a ek ref t} (z : x = .key a ek (.test ref y t)) (z' : v.shut a ref = some h) : False := by
      subst z; simp [forced, z', ← same, quiet] at e
    have miss' : ¬ Hit h y (step F (update g (cell h (.tag y)) κ) x (v, l)).2.2 := fun a => (hit_step a).elim miss fun ⟨m, _⟩ =>
      let ⟨_, _, _, _, z, z', _⟩ := passed_added.1 m; tested z z'
    by_cases d : .told h y ∈ (step F (update g (cell h (.tag y)) κ) x (v, l)).2.2 ∨ ¬ (step F (update g (cell h (.tag y)) κ) x (v, l)).2.1.Hidden h
    · exact .inr (dead ⟨miss', .inr d⟩)
    have u := (turn_update (F := F) (g := g) (w := .own) (x := x) (y := .tag y) hid id (fun k m => by
      obtain ⟨a, ek, ref, z | ⟨_, z⟩, z'⟩ := tag_news m
      · exact d (.inl (List.mem_append_left _ (told_added.2 ⟨a, ek, ref, z, z'⟩)))
      · exact tested z z') κ).1
    exact .inl ⟨(congrArg Prod.fst u).trans (muted_none e _).symm, congrArg Prod.snd u, told, miss', not_not.1 (d <| .inr ·), (d <| .inl ·)⟩
  obtain ⟨a, ek, ref, rfl, z, n⟩ := forced_some e
  have sent {g h y} : .told h y ∉ added F g (.key a ek (.test ref y' t)) (v, l) := fun m => by
    obtain ⟨_, _, _, ⟨⟩, -⟩ := told_added.1 m
  by_cases w : look (update g (cell h (.tag y)) κ) v a (refAt ref) (.tag y') = t
  · by_cases u : (h', y') = (h, y)
    · cases u
      obtain rfl := (look_tag z).symm.trans w
      exact .inr (.won (fun _ => ind_le_one _) (fun t => (h, y, κ) ∈ t.2) (fun _ m => (ind_pos m).ge)
        (fun _ _ m => by rw [ev_denying]; exact List.mem_append_right _ m) List.mem_cons_self)
    refine .inr (dead ⟨fun i => (hit_step i).elim miss fun ⟨m, _⟩ => ?_, .inl fun c => ?_⟩)
    · obtain ⟨_, _, _, _, ⟨⟩, z', -⟩ := passed_added.1 m
      exact u (Prod.ext (Option.some.inj (z.symm.trans z')) rfl)
    · obtain ⟨p, q, i⟩ := List.append_of_mem (passed_added (s := (v, l)).2 ⟨a, ek, ref, t, rfl, z, w⟩)
      refine c (ever_append.2 (.inr ⟨p, _, q, i, .inl (.inr (.inr (.inr (.inl ⟨h', y', rfl, fun m => ?_⟩))))⟩))
      exact (List.mem_append.1 m).elim (fun m => sent (i ▸ List.mem_append_right _ (List.mem_cons_of_mem _ m))) fun m => n ((same ..).1 m)
  · refine .inl ⟨(decide_eq_false w).trans (if_pos (by rw [e]; rfl)).symm, rfl, told, fun i => (hit_step i).elim miss fun ⟨m, _⟩ => ?_, hid,
      fun m => (List.mem_append.1 m).elim sent quiet⟩
    obtain ⟨_, _, _, _, ⟨⟩, -, z'⟩ := passed_added.1 m
    exact w z'

/-! ## The sum -/
/-- The weight that the tested values put on a target. -/
def load (z : Early L ⊕ Spot L kem.CT) (b : List (Tried L kem)) : ℝ≥0∞ :=
  (b.map fun r => if z = .inr (cell r.1 (.tag r.2.1)) then (2 ^ 256)⁻¹ else 0).sum
theorem mean_tried (b : List (Tried L kem)) : mean (unif Key) (fun κ => ind ((h, y, κ) ∈ b)) ≤ load (.inr (cell h (.tag y))) b := by
  induction b with
  | nil => simp [load]
  | cons r b ih =>
    simp only [List.mem_cons]
    refine (mean_ind_or_le ..).trans (add_le_add ?_ ih)
    obtain ⟨h', y', t⟩ := r
    by_cases u : (h, y) = (h', y')
    · cases u
      simp only [Prod.mk.injEq, true_and, mean_ind_eq, unif_apply, if_true]
      simp [Key, ByteString]; norm_num
    · rw [mean_congr _ fun κ _ => ind_neg fun e => u (by cases e; rfl), mean_const]; exact zero_le
theorem sum_load (b : List (Tried L kem)) : ∑' z, load z b = b.length * (2 ^ 256)⁻¹ := by
  induction b with
  | nil => simp [load]
  | cons r b ih =>
    simp only [load, List.map_cons, List.sum_cons, ENNReal.tsum_add, tsum_ite_eq, List.length_cons] at ih ⊢
    rw [ih]; push_cast; ring
/-- **A tag that was not sent passes with chance at most one in 2 ^ 256 for each test.** -/
theorem tags_share : Share Forged fun _ _ _ _ m _ => m / 2 ^ 256 := by
  intro E L kem F B δ γ q m n o _ _
  have e : ENNReal.ofReal (m / 2 ^ 256) = m * (2 ^ 256)⁻¹ := by
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_ofNat,
      div_eq_mul_inv]
  refine (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 ((viewed_eq F _ B).trans_le (le_of_le_of_eq (mean_le _ fun κ _ => ?_) e.symm))
  have tame := o (publics κ)
  have nd := noDraw_looking (h := denying F) fun x t => noDraw_map _ (noDraw_booked F x t.1)
  let φ (z : Early L ⊕ Spot L kem.CT) (s : St L kem) := ind (∃ h y, z = .inr (cell h (.tag y)) ∧ Hit h y s.2)
  refine (mean_mono _ fun f _ => run_mono (ψ := fun s => ∑' z, φ z s) (fun s => ?_) _).trans (le_of_eq_of_le (by congr!)
    ((bets (ν := Spot.law) (p := B (publics κ)) (p' := B (publics κ)) (noDraw_looking (noDraw_booked F)) nd (fun f => (start κ f, []))
      (fun f => ((start κ f, []), [])) φ (fun z t => load z t.2) (fun f g i => ?_) fun f g z => ?_).trans
      (mean_le _ fun f _ => run_le_const nd fun g => ?_)))
  · by_cases a : Leads s.2 Forged
    · obtain ⟨e, t, i, ⟨h, y, a⟩, c⟩ := a
      exact (ind_le_one _).trans ((ind_pos ⟨h, y, rfl, e, t, i, a, c⟩).ge.trans (ENNReal.le_tsum (f := fun z => φ z s) (.inr (cell h (.tag y)))))
    · rw [ind_neg a]; exact zero_le
  · exact (mean_le _ fun _ _ => walk_le 0 (fun _ => (ind_neg nofun).le) ..).trans zero_le
  · by_cases a : ∃ h y, z = cell h (.tag y)
    swap; · exact (mean_le _ fun _ _ => walk_le 0 (fun _ => (ind_neg fun ⟨h, y, e, _⟩ => a ⟨h, y, Sum.inr.inj e⟩).le) ..).trans zero_le
    obtain ⟨h, y, rfl⟩ := a
    refine (mean_mono (unif Key) fun κ' _ => ?_).trans ((mean_walk (f := ev g (looking (denying F))) (unif Key)
      (fun κ' t => ind ((h, y, κ') ∈ t.2)) (B (publics κ)) _).le.trans (walk_mono (fun t => mean_tried (h := h) (y := y) (Prod.snd t)) _ _))
    rw [ev_looking, ev_looking, ev_booked]
    exact (walk_mono (fun s => ind_mono fun ⟨_, _, e, a⟩ => by cases e; exact a) ..).trans (walk_tag tame κ' _)
  · rw [ev_looking]
    refine look_bound (fun ρ t => t.2.length + ρ.m ≤ m) (fun ρ t i => ?_) (fun ρ x t a i => ?_) tame (by simp [Room.first])
    · rw [sum_load]; gcongr; omega
    · rw [ev_denying]
      have := a.2.2.1
      rcases e : forced t.1 x with _ | b
      · simp only [Room.next, Option.toList, List.nil_append]; omega
      · obtain ⟨_, _, _, rfl, -⟩ := forced_some e
        simp only [Room.next, Option.toList, List.cons_append, List.nil_append, List.length_cons, Door.asks, Bool.not_false, Bool.toNat_true] at this ⊢
        omega
theorem tags : Tags := tags_share.part
end Graupel.Reshare.Moves.Rare
