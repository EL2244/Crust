import Rime.BoundSessions.Proof.HashBytes.StrayAt
import Rime.BoundSessions.Proof.HashBytes.StrayBack
import Rime.Proof.HashBytes.Stray
open Common.Hop
namespace Rime.BoundSessions.Whole
export Rime.Whole (Vk avg_add game_on lazy_le₃ leaves_at log_grows one_le_val proper_le true_of val_le_one)
end Rime.BoundSessions.Whole
noncomputable section
namespace Rime.BoundSessions.Whole
open Classical Function Shared.Games Shared.GamesRime Common Rime.BoundSessions.Encoding
open scoped ENNReal
variable {G : Setting} {T : Signer G} {C : Coding T} {whole : Bool} {g : (z : Bytes ⊕ Ora T) → Both C z}
abbrev Log (T : Signer G) := Seen (Ora.Ans (T := T))
def Hit (l : Log T) : Prop := ∃ a ∈ l, Rare a.1 a.2
def opening (T : Signer G) : X T (Vk G × State T) := raise ((BoundSessions.game T .weak).first ())
def noting (x : Call T) (s : State T × Log T) : X T (x.Reply × State T × Log T) :=
  if x.isOra then (fun r => (r.1, r.2, s.2)) <$> BoundSessions.answer x s.1
  else (fun r => (r.1.1, r.1.2, r.2)) <$> (BoundSessions.answer x s.1).serve (logger fips) s.2
def rareEnd (l : Last T) (a : Forgery G) (s : State T × Log T) : X T Bool :=
  (fun r => decide (Hit r.2)) <$> (raise (l a s.1)).serve (logger fips) s.2
def halfEnd (f : Forgery G) (s : State T) : X T Bool := (fun o => decide (Marked s ∨ o.isSome ∧ Half f.recoveryData.publicValues.rho)) <$> found f s
theorem rare_fips (z : Ora T) (v : z.Ans) (h : Rare z v) : fips z := by cases z <;> first | rfl | exact h.elim
theorem marked_stays (x : Call T) (s : State T) : Leaves (fun r => s.signers ⊆ r.2.signers) (BoundSessions.answer x s) := by
  cases x <;> simp only [BoundSessions.answer] <;> repeat' split
  all_goals first
    | exact leaves_map _ fun _ => List.Subset.refl _ | exact List.Subset.refl _ | exact leaves_map _ fun _ => List.subset_append_left ..
    | exact leaves_bind (leaves_true _) fun _ _ => leaves_map _ fun _ => List.Subset.refl _
    | exact leaves_bind (leaves_true _) fun _ _ => leaves_map _ fun _ => List.subset_append_left ..
theorem rare_one (δ : Table T) {α : Type} (p : X T α) {m : Log T} (h : Hit m) :
    1 ≤ fixed δ ((fun r => decide (Hit r.2)) <$> p.serve (logger fips) m) true := by
  refine true_of fun b hb => ?_
  rw [fixed_map] at hb
  obtain ⟨r, hr, rfl⟩ := (PMF.mem_support_map_iff ..).1 hb
  obtain ⟨a, ha, e⟩ := h
  exact decide_eq_true ⟨a, log_grows _ _ _ _ r hr ha, e⟩
theorem hit_val (δ : Table T) (l : Last T) (p : Prog (Ask C) Ask.Reply (Forgery G)) (s : State T × Log T) (h : Hit s.2) :
    1 ≤ val (hostAt C whole g δ noting) (fun a t => fixed δ (rareEnd l a t) true) p s := by
  refine one_le_val (fun s => Hit s.2) (fun a s d => rare_one δ _ d) (fun x s d r hr => ?_) p s h
  rcases x with z | ⟨x, ok⟩
  · obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr; exact d
  · obtain ⟨a, ha, e⟩ := d
    change r ∈ (fixed δ (noting x s)).support at hr
    unfold noting at hr
    split_ifs at hr <;> rw [fixed_map] at hr <;> obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    · exact ⟨a, ha, e⟩
    · exact ⟨a, log_grows _ _ _ _ y hy ha, e⟩
theorem marked_val (δ : Table T) (p : Prog (Ask C) Ask.Reply (Forgery G)) (s : State T) (h : Marked s) :
    1 ≤ val (hostAt C whole g δ BoundSessions.answer) (fun a t => fixed δ (halfEnd a t) true) p s := by
  refine one_le_val Marked (fun a s d => true_of fun b hb => ?_) (fun x s d r hr => ?_) p s h
  · rw [halfEnd, fixed_map] at hb
    obtain ⟨r, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hb
    exact decide_eq_true (.inl d)
  · rcases x with z | ⟨x, ok⟩
    · obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr; exact d
    · obtain ⟨a, ha, e⟩ := d
      exact ⟨a, leaves_at δ (marked_stays x s) r hr ha, e⟩
variable {l : Last T} {Inv : State T → Prop} {δ δL δR : Table T}
theorem last_le (O : Orderly C l Inv) (hL : ∀ z, Good C z → δL z = δ z) (hR : ∀ z, Good C z → δR z = δ z) (f s m) (i : Inv s) :
    fixed δL (raise (l f s)) true ≤ fixed δR (raise (l f s)) true + fixed δ (rareEnd l f (s, m)) true + fixed δ (halfEnd f s) true := by
  have one (b : Bool) : indB b ≤ 1 := by cases b <;> simp [indB]
  by_cases h : Half f.recoveryData.publicValues.rho
  · obtain ⟨k, e, n⟩ := O.shape f s
    have := proper_le (F := fun o => fixed δL (k o) true) (F₁ := fun _ => 0)
      (F₂ := fun r => fixed δ ((fun r => decide (Hit r.2)) <$> (k r.1).serve (logger fips) r.2) true)
      (F₃ := fun o => indB (decide (Marked s ∨ o.isSome ∧ Half f.recoveryData.publicValues.rho))) rare_fips hL hR (fun _ => PMF.coe_le_one ..)
      (fun o _ _ => by
        cases o with
        | none => rw [n]; simp [fixed_pure]
        | some o => exact (PMF.coe_le_one ..).trans (le_add_self.trans' (by simp [indB, h])))
      (fun _ _ d => rare_one δ _ d) (O.found f s i) m
    rw [rareEnd, halfEnd, e, fixed_bind, bind_true, fixed_map δ _ (found f s), map_true]
    refine this.trans (add_le_add (add_le_add ((avg_const ..).le.trans zero_le) (le_of_eq ?_)) le_rfl)
    have sb : (found f s >>= k).serve (logger fips) m = (found f s).serve (logger fips) m >>= fun r => (k r.1).serve (logger fips) r.2 :=
      Law.serve_bind ..
    rw [sb, _root_.map_bind, fixed_bind, bind_true]
  · have := proper_le (F := indB) (F₁ := indB) (F₂ := fun r => indB (decide (Hit r.2))) (F₃ := fun _ => 0) rare_fips hL hR one
      (fun _ _ _ => le_self_add.trans le_self_add) (fun _ m d => by simp [indB, show Hit m from d]) (O.last f s i h) m
    rw [avg_true, avg_true, avg_const] at this
    rw [rareEnd, fixed_map, map_true]
    exact this.trans (add_le_add le_rfl zero_le)
theorem val_le (O : Orderly C l Inv) (hL : ∀ z, Good C z → δL z = δ z) (hR : ∀ z, Good C z → δR z = δ z)
    (p : Prog (Ask C) Ask.Reply (Forgery G)) : ∀ s m, Inv s ∨ Marked s →
    val (hostAt C whole g δL BoundSessions.answer) (fun a t => fixed δL (raise (l a t)) true) p s ≤
      val (hostAt C whole g δR BoundSessions.answer) (fun a t => fixed δR (raise (l a t)) true) p s +
      val (hostAt C whole g δ noting) (fun a t => fixed δ (rareEnd l a t) true) p (s, m) +
      val (hostAt C whole g δ BoundSessions.answer) (fun a t => fixed δ (halfEnd a t) true) p s := by
  have mk (p s) (d : Marked s) {a b : ℝ≥0∞} : val (hostAt C whole g δL BoundSessions.answer) (fun a t => fixed δL (raise (l a t)) true) p s ≤
      a + b + val (hostAt C whole g δ BoundSessions.answer) (fun a t => fixed δ (halfEnd a t) true) p s :=
    (val_le_one _ (fun _ _ => PMF.coe_le_one ..) ..).trans ((marked_val δ p s d).trans le_add_self)
  induction p with
  | ret a => rintro s m (i | d); exacts [by simp only [val_ret]; exact last_le O hL hR a s m i, mk _ s d]
  | draw q k ih => intro s m i; simp only [val_draw, ← avg_add]; exact avg_le_avg fun b _ => ih b s m i
  | ask x k ih =>
    rintro s m (i | d)
    swap; · exact mk _ s d
    simp only [val_ask]
    rcases x with z | ⟨x, ok⟩
    · simp only [hostAt, avg_pure]; exact ih _ s m (.inl i)
    · have o : x.isOra = false := by cases x <;> first | rfl | exact ok.elim
      simp only [hostAt, noting, o, Bool.false_eq_true, if_false, fixed_map, avg_map]
      exact proper_le rare_fips hL hR (fun _ => val_le_one _ (fun _ _ => PMF.coe_le_one ..) ..) (fun r m h => ih r.1 r.2 m h)
        (fun r m d => hit_val δ l _ (r.2, m) d) (O.host x s ok i) m
def logging (T : Signer G) : X T (Vk G × State T × Log T) := (fun r => (r.1.1, r.1.2, r.2)) <$> (opening T).serve (logger fips) []
theorem worth_le (O : Orderly C l Inv) (hL : ∀ z, Good C z → δL z = δ z) (hR : ∀ z, Good C z → δR z = δ z) (A : Attacker C) :
    worth C whole g δL (opening T) BoundSessions.answer (fun a t => raise (l a t)) A ≤
      worth C whole g δR (opening T) BoundSessions.answer (fun a t => raise (l a t)) A + worth C whole g δ (logging T) noting (rareEnd l) A +
      worth C whole g δ (opening T) BoundSessions.answer halfEnd A := by
  simp only [worth, logging, fixed_map, avg_map]
  exact proper_le rare_fips hL hR (fun _ => val_le_one _ (fun _ _ => PMF.coe_le_one ..) ..)
    (fun r m h => val_le O hL hR _ r.2 m (.inl h)) (fun r m d => hit_val δ l _ (r.2, m) d) O.first []
theorem typed_on (l : Last T) : typed l = Game.on Ora.law (opening T) BoundSessions.answer fun a s => raise (l a s) :=
  (game_on _).trans (by congr 1; funext x s; exact raise_lower _)
theorem rarely_on (l : Last T) : rarely l = Game.on Ora.law (logging T) noting (rareEnd l) := by
  unfold rarely Game.logged
  congr 1
  funext x s
  exact congrArg (fun p : X T (x.Reply × State T) => if x.isOra then (fun r => (r.1, r.2, s.2)) <$> p
    else (fun r => (r.1.1, r.1.2, r.2)) <$> p.serve (logger fips) s.2) (raise_lower (BoundSessions.answer x s.1))
theorem halved_on : halved T = Game.on Ora.law (opening T) BoundSessions.answer halfEnd :=
  (typed_on _).trans (by congr 1; funext a s; exact raise_lower _)
theorem count_both (S : C.Sound) (z : Bytes ⊕ Ora T) : Countable (Both C z) := by
  rcases z with _ | x | _ | x | _
  · infer_instance
  · cases x
    case draw x => cases x <;> infer_instance
    case dealDraw x => cases x <;> infer_instance
    all_goals infer_instance
  · infer_instance
  · exact S.count x
  · infer_instance
theorem both_ways : Strays ∧ Back := by
  refine ⟨fun G T C whole l Inv A S O => ?_, fun G T C whole l Inv A S O => ?_⟩
  all_goals
    intro B
    have := count_both S
    simp only [B, typed_on, rarely_on, halved_on, comp_on]
    simp only [mid, chance_on]
    refine lazy_le₃ (V := Both C) _ _ _ _ _ fun g => ?_
    have a := comp_at C whole g (opening T) BoundSessions.answer (fun a s => raise (l a s)) (fun _ _ => rfl) A
    have b := comp_at C whole g (logging T) noting (rareEnd l) (fun _ _ => rfl) A
    have c := comp_at C whole g (opening T) BoundSessions.answer halfEnd (fun _ _ => rfl) A
    have d := mid_at C whole g S (opening T) (fun a s => raise (l a s)) A
  · exact d.le.trans ((worth_le O (read_good C g S) (fun _ _ => rfl) A).trans (add_le_add (add_le_add a.ge b.ge) c.ge))
  · exact a.le.trans ((worth_le O (fun _ _ => rfl) (read_good C g S) A).trans (add_le_add (add_le_add d.ge b.ge) c.ge))
theorem strays (_ : Tools) : Strays := both_ways.1
theorem back (_ : Tools) : Back := both_ways.2
end Rime.BoundSessions.Whole
