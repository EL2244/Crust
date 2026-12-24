import Refine.Rime87.Proof.Coordinator.Revealed
/-! # coordinator.rs: the Sign requests -/
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Tie.Coord
variable [Form]
set_option linter.unusedSectionVars false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common Rust rime Rime.Mldsa87.Encoding Sess
variable {φ : Fns} {ρ : Row} {κ : Caps ρ.n} {O : Oracles φ κ}
variable {y : group.Group} {g : Group (G φ κ)} {x : coordinator.Session} {t : Desk φ κ}

theorem cut_all {K : ℕ} {β : Type} {w : Fin K → Bool} (h : w = fun _ => true) (p : Fin K → Option β) : cut w p = p :=
  funext fun k => by simp [cut, h]
theorem open_all_spec [rime.Ext] (hX : Computes φ O) (hy : Keyed O y g) (h : IsDesk O g x t) (s1 : 1 ≤ t.stage)
    (v : Slice (alloc.vec.Vec U8)) (hv : v.val.length = ρ.t) : let sd (j : Fin ρ.n) : Seed := fix 48 (entry v.val (listOf t.S.1) j)
    coordinator.Session.open_all x y v ⦃ r => ∃ fine w, Verdict ρ.t (fun m => ∀ hm : m < (listOf t.S.1).length,
      (entry v.val (listOf t.S.1) (listOf t.S.1)[m]).length = 48 ∧
        (hs O (.commit g.gid (listOf t.S.1)[m] (sd (listOf t.S.1)[m]))).1 = t.cm (listOf t.S.1)[m])
      (fun m => .Party x.members.val[m]!) fine w ∧ if fine then ∃ p out, r = .Ok (p, out) ∧ ArePads g O p.val (listOf t.S.1) sd ∧
        Each out.val (listOf t.S.1) fun j => signBytes (t.hd j) t.S sd else r = .Err w ⦄ := by
  intro sd
  obtain ⟨-, tn, n5, -⟩ := sizes ρ hy.row.mem
  have := big
  unfold coordinator.Session.open_all coordinator.Session.open_clear
  simp only [h.bound, Bool.false_eq_true, if_false]
  refine spec_bind (pads_spec hX hy h s1 v hv) ?_
  rintro r ⟨fine, w, hw, ha⟩
  cases fine
  · subst ha
    refine try_err _ _ ?_
    dsimp only; rw [Sess.residual]; exact (spec_ok _).2 ⟨_, w, hw, rfl⟩
  obtain ⟨pads, rfl, hp⟩ := (if_pos rfl).mp ha
  have l48 (m) (hm : m < v.val.length) : (v.val[m]!).val.length = 48 := by
    have hm' : m < (listOf t.S.1).length := by rw [count, ← hv]; exact hm
    rw [← Rust.bytes_length, ← entry_at hv hm']; exact ((if_pos rfl).mp hw m (hv ▸ hm) hm').1
  refine try_ok _ _ (spec_bind (seeds_of_spec v (by omega) l48) fun sds ⟨a1, a2⟩ =>
    spec_bind (addressed_spec _ _ (by rw [deref_val]; omega)) fun out ho => (spec_ok _).2 ⟨_, w, hw, (if_pos rfl).mpr ⟨_, _, rfl, hp, ?_⟩⟩)
  show owned out.val = _
  rw [ho, deref_val, deref_val, show (fun a : Array U8 64#usize => bytes a.val ++ bytes sds.val) = (· ++ bytes sds.val) ∘ (bytes ·.val) from rfl,
    ← List.map_map, h.handles, List.map_map, a1, hv]
  refine List.map_congr_left fun j hj => congrArg (B.bytes (t.hd j) ++ ·) ?_
  rw [← range_members t.S _ j]
  refine List.flatMap_congr fun m hm => ?_
  have hm : m < ρ.t := List.mem_range.1 hm
  rw [List.getD_eq_getElem _ _ (count t.S ▸ hm)]
  dsimp only [sd]
  rw [entry_at hv, bytes_fix_self _ (by simpa using l48 m (hv ▸ hm))]
theorem revealed_spec [rime.Ext] (hX : Computes φ O) (hy : Keyed O y g) (R : Links φ κ) (hR : R.desk = IsDesk O) (h : IsDesk O g x t)
    (v : Slice (alloc.vec.Vec U8)) : coordinator.Session.revealed x y v ⦃ r x' =>
    let sd (j : Fin ρ.n) : Seed := fix 48 (entry v.val (listOf t.S.1) j)
    let t' : Desk φ κ := { t with pad := ∑ j ∈ t.S.1, (hs O (.commit g.gid j (sd j))).2 }
    if Form.mode = .wanted then Refuses r .refused ∧ R.desk g x' t else
    AtStage R g t 2 v r x' (fun j b => b.length = 48 ∧ (hs O (.commit g.gid j (sd j))).1 = t.cm j)
      (if ∀ k, t'.pick O g k = none then Refuses r .nobody ∧ R.desk g x' t else
        Gives r (fun out => Each out.val (listOf t.S.1) fun j => signBytes (t.hd j) t.S sd) ∧
          R.desk g x' { t' with stage := 3, made := (Finset.univ.filter fun k => (t'.pick O g k).isSome).card }) ⦄ := by
  obtain ⟨t2, tn, n5, -, k256, -⟩ := sizes ρ hy.row.mem
  have := big
  unfold coordinator.Session.revealed AtStage
  rw [hR]
  dsimp only
  rw [ready_at h hy.gid, bind_tc_ok]
  by_cases c0 : t.stage ≠ 2 ∨ v.length ≠ ρ.t
  · rw [if_pos (by exact c0)]
    refine try_err _ _ ?_
    dsimp only; rw [Sess.residual, bind_tc_ok, spec_ok]
    simp only [uncurry', if_pos c0, ite_self]; exact ⟨⟨_, rfl, rfl⟩, h⟩
  rw [if_neg (by exact c0)]
  simp only [if_neg c0]
  obtain ⟨s0, hv⟩ : t.stage = 2 ∧ v.val.length = ρ.t := by simpa using c0
  refine try_ok _ _ ?_
  dsimp only
  by_cases md : Form.mode = .wanted
  · rw [if_pos (by simp [hy.row.wanted, md])]; exact (spec_ok _).2 ((if_pos md).mpr ⟨⟨_, rfl, rfl⟩, h⟩)
  rw [if_neg (by simp [hy.row.wanted, md])]
  simp only [if_neg md]
  refine spec_bind (open_all_spec hX hy h (by omega) v hv) ?_
  rintro r ⟨fine, w, hw, ha⟩
  refine Rime.Tie.Heard.heard_bind ?_
  rw [hw.judging h.members fun m hm => ⟨fun a => not_not.2 (a hm), fun a _ => not_not.1 a⟩]
  cases fine
  · subst ha
    refine try_err _ _ ?_
    dsimp only; rw [Sess.residual, bind_tc_ok]; exact (spec_ok _).2 ⟨⟨_, rfl, rfl⟩, h⟩
  rw [if_pos rfl] at ha
  obtain ⟨pads, out, rfl, hp, ho⟩ := ha
  obtain ⟨c1, c2, c3, c4⟩ := h.commits (by omega)
  obtain ⟨e1, e2, e3, e4⟩ := h.text (by omega)
  have l3 : x.ctx.val.length < 256 := by rwa [of_bytes e1]
  have l4 : x.msg.val.length + 2 ^ 22 ≤ Usize.max := by rwa [of_bytes e2]
  refine try_ok _ _ (spec_bind (mu_spec hX hy _ _ (by rwa [deref_val]) (by rw [deref_val, deref_val]; omega)) fun mu hmu =>
    spec_bind (steer_all_spec hX hy mu _ (by rw [deref_val]; exact c2) _ (by rw [deref_val]; exact hp)) fun picks hk => ?_)
  rw [deref_val, deref_val, e1, e2] at hmu
  rw [hmu, padOf_listOf] at hk
  generalize ht' : ({ t with pad := ∑ j ∈ t.S.1, (hs O (.commit g.gid j (fix 48 (entry v.val (listOf t.S.1) j)))).2 } : Desk φ κ) = t'
  have mu' : t'.mu O g = muAt O g t.ctx t.msg := by
    subst ht'; simp only [Desk.mu, digest, value_bind, value_pure, value_hf]; rfl
  have hk : ArePicks g picks.val (t'.mu O g) t'.opened (t'.pick O g) := by
    unfold Desk.pick; rw [mu']; subst ht'; exact hk
  refine spec_bind (some_spec (by rw [deref_val]; exact hk)) fun q hq => ?_
  cases q
  · have : ∀ k, t'.pick O g k = none := fun k => by simpa using fun a => (nomatch hq.2 ⟨k, a⟩ : False)
    exact (spec_ok _).2 ((if_pos this).mpr ⟨⟨_, rfl, rfl⟩, h⟩)
  have : ¬ ∀ k, t'.pick O g k = none := fun a => by obtain ⟨k, hk⟩ := hq.1 rfl; simp [a k] at hk
  have m0 : x.made.val = 0 := h.made.1.trans (h.made.2 (by omega))
  refine spec_bind (count_picks_spec k256 (by rw [deref_val]; exact hk)) fun n hn =>
    spec_bind (U64.add_spec (by scalar_tac)) fun n' hn' => (spec_ok _).2 ((if_neg this).mpr ⟨⟨_, rfl, ho⟩, ?_⟩)
  subst ht'
  have all := h.want (by omega) md
  exact ⟨rfl, fun _ _ => all, h.bound, h.gid, h.set, h.members, h.handles, ⟨by rw [hn', m0, hn, zero_add], by simp⟩,
    ⟨h.passed.1, fun _ => h.passed.2 (by omega)⟩, fun _ => ⟨c1, c2, c3, c4⟩, fun _ => ⟨e1, e2, e3, e4⟩,
    fun _ => by rw [show cut _ _ = _ from cut_all all _]; exact hk, by simp, by simp⟩
end Rime.Mldsa87.MaskedForm.Tie.Coord
