import Aggregate.Flat3.Witness.Accepts
import Aggregate.Registered.Proof.Bounds
open Aggregate.Flat3.Live Aggregate.Iop.Fields Aggregate.Iop.MessageClaim Aggregate.Iop.WordReading

/-! # The registered form: the check accepts on some values of the hash -/

noncomputable section
namespace Aggregate.Registered
open Classical Finset Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot Aggregate.Iop Aggregate.Iop.Compile Aggregate.Iop.CompileOuter Aggregate.Iop.WordReading Aggregate.Iop.Inner Aggregate.Iop.Inner.Trees
open Aggregate.Flat Aggregate.Flat3.Live
open Aggregate.Flat3 (Plan FollowsQ nine five andThen Srt Val Tx Act Yields yields_bind yields_pure codes)
open Aggregate.Iop.Fields (K)
open Aggregate.Reader (Nw cut)

namespace Live
variable {E : Type} [Field E] [Fintype E] [CharP E 2] {A : Type}

/-! ## The rounds before the opening -/

theorem one_sum (a : ℕ) (p : ℕ → E) (v : E) : ∑ b : Fin (2 ^ a), eqv a p b * v = v := by
  rw [← sum_mul, Fin.sum_univ_eq_sum_range (fun b => eqv a p b), Keccak.sum_eqv, one_mul]
theorem one_four (p : ℕ → E) (v : E) : ∑ b : Fin 4, eqv 2 p b * v = v := one_sum 2 p v
theorem cat0 (a : ℕ) : cat a (0 : ℕ → E) 0 = 0 := funext fun k => by unfold cat; split <;> rfl
theorem m_bottom (nr w : ℕ) (v : E) (st : E × (ℕ → E)) (h : st.2 = 0) :
    May (· = ⟨0, 0, 0, v, 0, 0, 0, 1⟩) (bottom nr w st) := by
  refine m_bind (fun o ho => ?_) (m_plain _ _ (by simp))
  subst ho
  refine m_send ((1, 0), 0, 0) ?_
  refine m_check (by simp) (m_draw 0 (m_bind (fun a ha => ?_) (m_over m_diff _ _)))
  have a0 : a.2 = 0 := ha.2 (by rw [h]; funext k; simp [Function.update_apply])
  refine m_bind (Q := (· = (1, 0))) (fun e he => ?_) (m_send (1, 1) (m_draw 0 ?_))
  · subst he
    refine m_bind (fun c hc => ?_) (m_over m_diff _ _)
    refine m_send (fun _ => v) ?_
    refine m_check (by rw [hc.1]; simp [Flat3.Live.two]) (m_draw 0 (m_ret ?_))
    rw [hc.2 a0, h, point0]
    simp only [one_four]
    congr <;> funext k <;> simp [cat, drop]
  · exact m_check (by rw [ha.1]; simp) (m_ret (by simp))
theorem m_headed {M S : Type} {Q : S → Prop} (k ks) {ok : M → Prop} {c : M → E} {next} (m : M) (h : ok m)
    (hn : May Q (next m (c m, 0))) : May Q (headed k ks ok c 0 next) :=
  m_send (m, 0) (m_check h (m_draw 0 (m_bind (fun o ho => by
    rwa [show o = (c m, 0) from Prod.ext (ho.1.trans (by simp)) (ho.2 (up0 _))]) (m_over (m_eq _) _ _))))
theorem m_four (v w : E) : May (· = (w, 0)) (four ⟨0, 0, 0, v, 0, 0, 0, 1⟩ (1, 0)) :=
  m_send (fun _ => w) (m_check (by simp) (m_draw 0 (m_ret (Prod.ext (one_four _ _) (by rw [point0]; exact cat0 2)))))
theorem merged0 (w : ℕ) (v : E) : merged w ⟨0, 0, 0, v, 0, 0, 0, 1⟩ = (1, 0) := by
  simp [merged]; rfl
theorem m_kept (d : ℕ) (ks) (c : E) : May (· = (c, 0)) (overCoords (eqRound d) ks (c, 0)) :=
  m_mono (fun _ h => Prod.ext h.1 (h.2 rfl)) (m_over (m_eq _) _ _)
theorem m_powers (o : Rows) (η : ℕ → E) :
    May (fun _ => True) (o.powers η (ext (o.hx + 16) (o.first η) 0 * ext (o.hx + 16) (o.second η) 0, 0)) := by
  refine m_send 0 (m_check (by simp) (m_draw 0 (m_bind (fun t ht => ?_) (m_plain _ _ (by simp)))))
  subst ht
  refine m_headed _ _ 1 (by rw [Flat3.Live.two, mul_zero]) (m_bind (Q := (·.2 = 0)) (fun d hd => ?_)
    (m_send ![1, 1, 1, 1] (m_draw 0 (m_check (by simp) (m_ret rfl)))))
  refine m_bind (fun n hn => m_bind (fun b hb => ?_) (m_bottom _ _ (∑ i ∈ range (2 ^ (o.hx + 4 + 1)), ∑ j ∈ range (2 ^ 7),
    ∑ l ∈ range 64, eqv (o.hx + 4 + 1) 0 i * eqv 7 0 j * eqv 6 0 l * if o.digit j i l then 1 else 0) n hn))
    (m_layers _ _ _ _ (by rw [hd, point0]; exact shift0 _ _))
  subst hb
  refine m_check ⟨rfl, fun _ _ => by simp⟩ ?_
  rw [merged0]
  refine m_bind (fun s hs => ?_) (m_kept 4 _ 1)
  subst hs
  refine m_bind (fun v hv => ?_) (m_four _ (ext 13 (Rows.square η) 0))
  exact m_check (by rw [hv]) (m_ret trivial)
theorem m_trees (o : Rows) {g : ℕ} (hg : g < 64) : May (fun _ => True) (o.trees (E := E) g) := by
  unfold Rows.trees
  refine m_ground hg (0, 0) (m_bind (fun n hn => ?_) (m_layers _ _ _ _ (point0 _)))
  refine m_send 0 (m_draw 0 (m_bind (fun c hc => m_bind (fun b hb => ?_) (m_bottom _ _ 0 c hc))
    (m_layers _ _ _ _ (by show cat _ n.2 (Inner.point 0) = 0; rw [hn, point0, cat0]))))
  subst hb
  beta_reduce
  rw [merged0]
  refine m_headed _ _ 0 ⟨by simp, fun _ _ => by simp⟩ (m_bind (fun t ht => ?_)
    (m_four _ (ext (o.hx + 16) (o.first (Inner.point (m := 14) 0)) 0 * ext (o.hx + 16) (o.second (Inner.point (m := 14) 0)) 0)))
  subst ht
  exact m_bind (fun u hu => by subst hu; exact m_bind (fun _ _ => m_ret trivial) (m_powers _ _)) (m_kept _ _ _)

theorem m_digits : ∀ (ks : List ℕ) (st), May (fun _ => True) (digitRounds five ks st)
  | [], _ => m_ret trivial
  | _ :: ks, _ => m_send 0 (m_draw 0 (m_digits ks _))
theorem m_first (P : Pub) {g : Option ℕ} (hg : ∀ a ∈ g, a < 64) : May (fun _ => True) (P.first nine five g) := by
  have {C} [Fintype C] [Nonempty C] {k : C → Prot (Mid Flat3.F9 Flat3.G5)} (h : May (fun _ => True) (k (Classical.arbitrary C))) :
      May (fun _ => True) (drawn g C k) := by
    cases g
    exacts [m_draw _ h, m_ground (hg _ rfl) _ h]
  exact this (m_bind (fun _ _ => m_bind (fun _ _ => m_bind (fun _ _ => m_send 0 (m_draw 0 (m_bind (fun _ _ =>
    m_bind (fun _ _ => m_ret trivial) (m_both _ _ _)) (m_digits _ _)))) (m_digits _ _)) (m_both _ _ _)) (m_both _ _ _))
theorem m_second (P : Pub) (o d rows) : May (fun _ => True) (P.second nine five o d rows) := by
  refine m_bind (fun t _ => ?_) (m_both _ _ _)
  let v : Fin 14 → Word := fun k => .ofNat _ (if k.val < 9 then nine.coord t.1.1 k else five.coord t.2.1 (k - 9))
  have row : ∀ y ∈ range (2 ^ P.r), ∀ k < 14, (Inner.point (Inner.point (fun _ : Fin (2 ^ P.r) => v) y) k).val + (if 9 ≤ k then
      2 ^ 64 * field (fun i => (Inner.point (0 : Fin ((5 * (P.top - 64) * 2 ^ P.r + 63) / 64) → Word) i).val)
        ((P.top - 64) * (5 * y + (k - 9))) (P.top - 64) else 0) =
      if k < 9 then nine.coord t.1.1 k else five.coord t.2.1 (k - 9) := fun y hy k hk => by
    have z : ∀ i, (Inner.point (0 : Fin ((5 * (P.top - 64) * 2 ^ P.r + 63) / 64) → Word) i).val = 0 := fun i => by
      unfold Inner.point; split <;> rfl
    have := nine_seven.2.1 t.1.1 k
    have := five_four.2.1 t.2.1 (k - 9)
    simp only [z, field, Nat.zero_testBit, Bool.false_eq_true, if_false, sum_const_zero, mul_zero, ite_self, add_zero]
    rw [Inner.point, dif_pos hk, Inner.point, dif_pos (mem_range.1 hy)]
    have : p < 2 ^ 64 := by decide
    exact Nat.mod_eq_of_lt (show (if k < 9 then nine.coord t.1.1 k else five.coord t.2.1 (k - 9)) < 2 ^ 64 by
      split_ifs <;> omega)
  refine m_send (fun _ => v, 0) (m_check ?_ (m_check ?_ (m_ret trivial)))
  · refine (sum_congr rfl fun y hy => congrArg _ (Eq.trans (sum_congr rfl fun k hk => ?_) (nine_seven.2.2.1 t.1.1))).trans
      (by rw [← sum_mul, sum_eqR, one_mul])
    have : k < 9 := mem_range.1 hk
    simp only [row y hy k (by omega), if_pos this]
  · refine (sum_congr rfl fun y hy => congrArg _ (Eq.trans (sum_congr rfl fun k hk => ?_) (five_four.2.2.1 t.2.1))).trans
      (by rw [← sum_mul, sum_eqR, one_mul])
    have : k < 5 := mem_range.1 hk
    exact congrArg (fun z : ℕ => (z : Flat3.G5) * five.x ^ k) ((row y hy (9 + k) (by omega)).trans
      (by rw [if_neg (by omega), Nat.add_sub_cancel_left]))

variable [Algebra K E]
theorem m_boolean (Y : E) (n s lo w l p v) : May (fun _ => True) (boolean Y n s lo w l p v) :=
  m_draw 0 (m_send 0 (m_draw 0 (m_middle (by simp) (by simp) fun _ _ _ _ => m_draw 0 (m_ending fun q =>
    ⟨Inner.msgAt w q, CharTwo.add_self_eq_zero _⟩))))

/-! ## The opening -/

omit [Algebra K E] [CharP E 2] in
theorem m_then (low : ℕ) : ∀ m (h : E) pt, May (fun _ => True) (bindThen low m h pt)
  | 0, _, _ => m_send 0 (m_draw 0 (m_ret trivial))
  | m + 1, _, _ => m_send 0 (m_draw 0 (m_then low m _ _))
/-- The sizes that the path needs. -/
def Room (y : Sys) : Prop := y.pow.length = y.levels.length + 1 ∧ (∀ g ∈ y.pow, g < 64) ∧ y.gr < 64 ∧ 0 < y.tq ∧
  (∀ c ∈ y.treeCodes, 0 < c.queries ∧ 5 ≤ c.n) ∧ (∀ l ∈ y.levels, 0 < l.fold ∧ l.fold ≤ 5) ∧ y.levels ≠ []
theorem can_opening {y : Sys} (hy : Room y) {a : E} (a0 : a ≠ 0) (a1 : 1 + a ≠ 0) (s o p v k r) :
    Can (fun _ => True) (y.opening (E := E) s o p v k r) := by
  obtain ⟨h1, h2, -, -, h3, h4, h5⟩ := hy
  have sw (t ids pr pc sl) : May (·.1.code = t.code) (switched (E := E) β t ids pr pc sl) :=
    m_draw 0 (m_bind (fun _ _ => m_ret (Q := fun o : Flat3.Word' E × E => o.1.code = t.code) rfl) (m_then _ _ _ _))
  refine can_after (Q := fun o => o.1.code = y.first ∧ o.2.1.code = y.second) ?_ ?_
  swap
  · unfold both
    refine m_send (fun _ : Fin 64 => o.val) ?_
    refine m_check (one_sum 6 _ _) (m_bind (fun R hR => ?_) (sw _ _ _ _ _))
    refine m_bind (fun b hb => ?_) (m_ones 1 0 0 0 _ _ _ (fun b _ h => by omega) fun e => by omega)
    refine m_send 0 ?_
    exact m_check (by rw [hb.1]; simp) (m_bind (fun G hG => m_ret ⟨hR, hG⟩) (sw _ _ _ _ _))
  rintro ⟨R, G, zj⟩ ⟨e, e'⟩
  dsimp only at e e' ⊢
  unfold Sys.treeCodes at h3
  rw [← e, ← e'] at h3
  rcases hl : y.levels with _ | ⟨lv, rest⟩
  · exact (h5 hl).elim
  rcases hp : y.pow with _ | ⟨g, gs⟩ <;> rw [hl] at h1 h3 h4 <;> rw [hp] at h1 h2
  · cases h1
  obtain ⟨c1, c2⟩ := h3 _ List.mem_cons_self
  obtain ⟨f1, f2⟩ := h4 _ List.mem_cons_self
  intro _
  refine can_after (Q := fun _ => True) (fun zd _ => ?_) (m_draw 0 (m_ret trivial))
  refine ⟨0, can_after (Q := (· = (0, 0))) (fun d hd => ?_) (m_ground (h2 g List.mem_cons_self) _ (m_ret rfl))⟩
  subst hd
  refine ⟨c1, rfl, (h3 _ (List.mem_cons_of_mem _ List.mem_cons_self)).1, rfl, can_after (fun o ho => ?_)
    (m_ones a _ (R.code.n + 1) 0 _ _ _ (fun b h h' => by omega) fun e => by omega)⟩
  refine can_after (Q := fun _ => True) (fun _ _ => can_boundaries gs rest _ _ (Nat.succ.inj h1)
    (fun g h => h2 g (List.mem_cons_of_mem _ h)) (fun c h => ?_) fun l h => h4 l (List.mem_cons_of_mem _ h)) ?_
  · exact h3 c (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))
  exact m_check ⟨by rw [ho.2 _ (by omega) (by omega)]; exact a1, fun b h1 h2 => by rw [ho.2 b h1 (by omega)]; exact a0⟩
    (m_ret trivial)
theorem can_through {R R' : Type} [Zero R] [Zero R'] {f : ℕ → R → R'} (hf : ∀ i, f i 0 = 0) {Q : A → Prop} :
    ∀ {q : Iop R' A}, Can Q q → Can Q (through f q)
  | .done _, h => h
  | .send _ _, ⟨m, h⟩ => ⟨m, can_through hf h⟩
  | .commit _ _ _, h => fun m => can_through hf (h m)
  | .chal _ _ _, ⟨c, hc, h⟩ => ⟨c, hc, can_through hf h⟩
  | .read i _ _ k, ⟨h1, h2, h⟩ => ⟨h1, h2, can_through hf ((congrArg (fun r => Can Q (k r)) (funext fun _ => hf i)).mpr h)⟩

/-! ## The interpreter -/

/-- From round r on, the step takes some words to its end on some values of the rounds up to r'. -/
def Goes [Flat3.Frame] (a : Act Unit) (r r' : ℕ) : Prop := ∃ (ws : List Word) (U₀ : ℕ → Val), ∀ U : ℕ → Val,
  (∀ i, r ≤ i → U i = U₀ i) → ∀ t : Tx, t.rest = ws → t.link.next.num.val = r →
    ∃ t', r ≤ r' ∧ Yields (fun c => some (Flat3.Live.hash U c)) a t () t'

omit [Field E] [Fintype E] [CharP E 2] [Algebra K E] in
theorem goes_on {c : Coins E} [Fact (c.hw ≤ 8)] {p : Plan} {next} {Q : A → Prop} {n : ℕ} : letI := frame c
    ∀ {q : Iop (ℕ → Word) A} {ss : List Step} {gs : List ℕ} {r : ℕ}, FollowsQ q ss → Can Q q → AllFit 8192 208 ss →
    gs.length = WordReading.rounds ss → r + WordReading.rounds ss ≤ n → n < 2 ^ 16 → (∀ a, Q a → Goes (next a 0) (r + WordReading.rounds ss) n) →
    Goes (playOn p next q ss gs 0) r n := by
  letI := frame c
  intro q
  induction q with
  | done o =>
    rintro ss gs r hf ⟨x, rfl, hx⟩ _ _ _ _ hk
    obtain rfl : ss = [] := by cases ss <;> exact hf
    rw [playOn]
    exact hk x hx
  | send _ k ih =>
    rintro _ gs r hf ⟨m, hc⟩ ha hl hr hn hk
    obtain ⟨d, ss, rfl, on, hf⟩ := Flat3.fq_send hf
    obtain ⟨v, rfl⟩ := on m
    obtain ⟨ws, U₀, h⟩ := ih _ (hf _) hc (allFit_cons.1 ha).2 hl hr hn hk
    refine ⟨List.ofFn v ++ ws, U₀, fun U hU t ht hr => ?_⟩
    obtain ⟨_, t1, a1, rfl, b1, c1⟩ := t_recv (U := U) (List.ofFn v) List.length_ofFn t _ ht hr
    obtain ⟨t', h0, h⟩ := h U hU t1 b1 c1
    refine ⟨t', h0, (on_send (F := frame c) k d ss gs 0).symm ▸ yields_bind.2 ⟨_, t1, a1, ?_⟩⟩
    rwa [show (fun i : Fin d.w => (List.ofFn v).getD i 0) = v from funext fun i => by simp]
  | commit i _ k ih =>
    intro _ gs r hf hc ha hl hr hn hk
    obtain ⟨d, ss, rfl, -, -, hf⟩ := Flat3.fq_commit hf
    obtain ⟨ws, U₀, h⟩ := ih _ (hf (d.run 0)) (hc _) (allFit_cons.1 ha).2 hl hr hn hk
    refine ⟨List.replicate d.w 0 ++ ws, U₀, fun U hU t ht hr => ?_⟩
    obtain ⟨_, t1, a1, rfl, b1, c1⟩ := t_recv (U := U) (List.replicate d.w 0) List.length_replicate t _ ht hr
    obtain ⟨t', h0, h⟩ := h U hU t1 b1 c1
    refine ⟨t', h0, (on_commit (F := frame c) k d ss gs 0).symm ▸ yields_bind.2 ⟨_, t1, a1, ?_⟩⟩
    simp only [zeros_getD]
    exact (Function.update_eq_self i (0 : ℕ → Flat3.Dig)).symm ▸ h
  | chal _ _ k ih =>
    rintro _ gs r hf ⟨x, hx, hc⟩ ha hl hr hn hk
    obtain ⟨d, ss, rfl, eμ, hf⟩ := Flat3.fq_chal hf
    obtain ⟨v, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 (eμ ▸ hx)
    obtain ⟨g, gs, rfl⟩ := List.exists_cons_of_length_eq_add_one hl
    obtain ⟨hd, ha⟩ := allFit_cons.1 ha
    have e : WordReading.rounds (.draw d :: ss) = WordReading.rounds ss + 1 := rfl
    rw [e] at hr hk
    obtain ⟨ws, U₀, h⟩ := ih _ (r := r + 1) (hf _) hc ha (Nat.succ.inj hl) (by omega) hn
      (by rwa [show r + 1 + WordReading.rounds ss = r + (WordReading.rounds ss + 1) by omega])
    refine ⟨List.replicate (min g 1) 0 ++ ws,
      Function.update U₀ r fun j => if h : 8 ≤ j.val ∧ j.val - 8 < d.w then v ⟨_, h.2⟩ else 0, fun U hU t ht hr' => ?_⟩
    obtain ⟨x, t1, a1, hx, b1, c1⟩ := t_draws (U := U) g d hd (r := r) (by omega) t _ ht hr'
    obtain ⟨t', -, h⟩ := h U (fun i h1 => (hU i (by omega)).trans (Function.update_of_ne (by omega) ..)) t1 b1 c1
    have ev : x = d.run v := by
      rw [hx, hU r le_rfl, Function.update_self]
      exact congrArg d.run (funext fun i => (dif_pos ⟨Nat.le_add_right _ _, (Nat.add_sub_cancel_left ..).trans_lt i.2⟩).trans
        (congrArg v (Fin.ext (Nat.add_sub_cancel_left ..))))
    exact ⟨t', by omega, (on_chal (F := frame c) k d ss g gs 0).symm ▸ yields_bind.2 ⟨_, t1, a1, ev ▸ h⟩⟩
  | read i n' xs k ih =>
    rintro ss gs r hf ⟨h0, rfl, hc⟩ ha hl hr hn hk
    obtain ⟨ws, U₀, h⟩ := ih _ (Flat3.fq_read hf _) hc ha hl hr hn hk
    refine ⟨List.replicate (p.width i) 0 ++ (List.replicate (p.depth i * c.hw) 0 ++ ws), U₀, fun U hU t ht hr => ?_⟩
    haveI : Nonempty (Fin n') := ⟨⟨0, h0⟩⟩
    obtain ⟨w, t1, y1, rfl, b1, c1⟩ := t_hint (U := U) _ List.length_replicate t _ ht hr
    obtain ⟨_, t2, y2, -, b2, c2⟩ := t_climb (U := U) ((frame c).tree i) (p.depth i) (List.replicate (p.width i) 0) t1 _ b1 c1
    obtain ⟨t', h0, h⟩ := h U hU t2 b2 c2
    refine ⟨t', h0, ?_⟩
    rw [on_read (F := frame c), show (univ.image (0 : Fin n' → ℕ)) = {0} from image_const univ_nonempty 0, sort_singleton]
    refine yields_bind.2 ⟨_, t1, Flat3.yields_mapM_cons.2 ⟨_, t1, [], yields_bind.2 ⟨_, t1, y1, yields_pure.2 ⟨rfl, rfl⟩⟩,
      Flat3.yields_mapM_nil.2 ⟨rfl, rfl⟩, rfl⟩, yields_bind.2 ⟨_, t2, y2, ?_⟩⟩
    exact (congrArg (fun z => Yields _ (playOn p next (k z) ss gs 0) t2 () t') (funext fun _ => funext fun j =>
      zeros_getD _ j)).mpr h

theorem zero_of_register [Flat3.Frame] (U rows) : ∀ h i, Outer.Ends (fun c => some (Flat3.Live.hash U c)) (register rows h i) 0
  | 0, _ => ⟨0, rfl, rfl⟩
  | h + 1, _ => Flat3.ends_bind'.2 ⟨0, zero_of_register U rows h _, Flat3.ends_bind'.2 ⟨0, zero_of_register U rows h _, 0, rfl, rfl⟩⟩

variable {c : Coins E} [Fact (c.hw ≤ 8)]
omit [Field E] [Fintype E] [CharP E 2] [Algebra K E] in
theorem ends_keyed {O : Type} (g : Cell (Srt (F := frame c)) → Val) (k n) {o : O} : ∀ {p : Flat3.Calls (F := frame c) O},
    Outer.Ends (fun i => some (g i)) p o → Outer.Ends (fun i => some (g i.2)) (keyed c k n p) o
  | .ret _, h => h
  | .draw _ _, ⟨b, h⟩ => ⟨b, ends_keyed g k n h⟩
  | .ask i _, ⟨u, h0, h⟩ => ⟨u, by cases i <;> exact h0, ends_keyed g k n h⟩

attribute [local irreducible] register Pub.first Pub.second Rows.trees in
theorem accepts_of (hc : Good c) (z : c.limbs 0 = 0) (hr : (∀ y ∈ c.classes, let P := pubOf (y, true) 0 0 []
      Room y ∧ (frontGrinds c y P).length = WordReading.rounds (frontSteps c P) ∧
        (backGrinds c y P).length = WordReading.rounds (backSteps c y P)) ∧
      ∀ n ∈ [6, 8, 10, 12, 14], ∀ r : Bool, (c.systems.lookup ((c.byte + n + if r then 0 else 32) % 256)).isSome) :
    Accepts c := by
  letI := frame c
  refine ⟨⟨⟨[List.replicate 1952 0], {0}, [], List.replicate 1920 0⟩, by decide, singleton_nonempty 0,
    singleton_subset_iff.2 (mem_range.2 one_pos), by decide, List.length_replicate.trans (by decide),
    fun a ha b hb _ => (mem_singleton.1 ha).trans (mem_singleton.1 hb).symm, fun pk h => ?_⟩, fun T x hx => ?_⟩
  · obtain rfl := List.mem_singleton.1 h
    obtain ⟨A, hA, -⟩ := Fips204.Twin.matrix_spec Flat.Live.matrix_ends
    exact ⟨List.length_replicate, _, by
      rw [show (Fips204.pkDecode Fips204.ml65 (List.replicate 1952 0)).1 = List.replicate 32 0 by rw [Fips204.pkDecode]; decide +kernel, hA]; rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, c.systems.lookup (byte c x).val = some y := Option.isSome_iff_exists.1 (hr.2 _ (indices hx).2.1 x.rounded)
  have hy' := class_of (mem_of_lookup hy)
  obtain ⟨-, -, fit⟩ := fits hc hx hy
  obtain ⟨room, g1, g2⟩ := hr.1 _ hy'
  obtain ⟨-, q1, q2, -⟩ := hc.shapes.1 _ hy'
  obtain ⟨-, -, l3, -, -, -, -, l8, -⟩ := hc.lines _ hy'
  set P := pubOf y #x.signers x.index x.ct
  obtain ⟨f, f'⟩ : AllFit 8192 208 (frontSteps c P) ∧ AllFit 8192 208 (backSteps c y.1 P) := allFit_append.1 (fit_of _ q1)
  replace q2 : WordReading.rounds (frontSteps c P) + WordReading.rounds (backSteps c y.1 P) ≤ 1024 := rounds_append _ _ ▸ q2
  have Y : c.Y ≠ 0 ∧ 1 + c.Y ≠ 0 := ⟨hc.ok.1.ne_zero 1, fun e => one_ne_zero
    (LinearIndependent.pair_iff.1 hc.ok.1 1 1 (by simpa using e)).1⟩
  have go : Goes (playOn (trees c y.1 P) (fun a roots => Flat3.absorb (c.absorbed P.n a.link.1) >>= fun _ =>
      playOn (trees c y.1 P) (fun _ _ t => Flat3.need (t.rest = []) t) (back c y.1 P (MessageClaim.sw x.message) a)
        (backSteps c y.1 P) (backGrinds c y.1 P) roots) (front c y.1 P) (frontSteps c P) (frontGrinds c y.1 P) 0) 0 1024 := by
    refine goes_on (Q := fun _ => True) (follows_front fit) ?_ f g1 (by omega) (by norm_num) fun a _ => ?_
    · unfold front
      refine can_after (Q := fun _ => True) (fun a _ _ => ?_)
        (m_draw 0 (m_send 0 (m_bind (fun _ _ => m_ret trivial) (m_first _ fun g hg => ?_))))
      · refine can_after (Q := fun b => b.2.2.1 = 0) (fun b hb => ?_)
          (m_draw 0 (m_send 0 (m_ground room.2.2.1 (0, 0, 0) (m_ret rfl))))
        refine ⟨room.2.2.2.1, funext fun _ => by rw [hb]; exact (by decide : position 0 = 0), can_after (Q := fun _ => True) (fun l _ => ?_) (m_bind (fun u _ => m_trees _
          (show y.1.top - c.less < 64 by omega)) (m_second _ _ _ _))⟩
        exact ⟨_, rfl, trivial⟩
      · unfold Coins.nonce at hg
        split at hg <;> cases hg
        omega
    · obtain ⟨ws, U₀, h⟩ := goes_on (p := trees c y.1 P) (next := fun _ _ t => Flat3.need (t.rest = []) t) (Q := fun _ => True)
        (r := 0 + WordReading.rounds (frontSteps c P)) (n := 1024) (follows_back hc.ok hy' (MessageClaim.sw x.message) a)
        (can_after (fun o _ => can_through (fun i => funext fun j => by
          unfold Coins.row
          split
          exacts [by simp [Fields.word], z]) (can_opening room Y.1 Y.2 _ _ _ _ _ _)) (m_boolean _ _ _ _ _ _ _ _)) f' g2
        (by omega) (by norm_num) fun _ _ => ⟨[], 0, fun _ _ t ht _ => ⟨t, by omega, Flat3.yields_need.2 ⟨ht, rfl⟩⟩⟩
      refine ⟨ws, U₀, fun U hU t ht hr => ?_⟩
      obtain ⟨_, t1, a1, -, b1, c1⟩ := t_absorb (U := U) (c.absorbed P.n a.link.1) t _ ht hr
      obtain ⟨t', h0, h⟩ := h U hU t1 b1 c1
      exact ⟨t', h0, yields_bind.2 ⟨_, t1, a1, h⟩⟩
  obtain ⟨ws, U, h⟩ := go
  set named := List.ofFn (Flat3.cv 0) ++ List.ofFn (0 : Flat3.Dig)
  have ln : named.length = 8 + c.hw := by simp only [named, List.length_append, List.length_ofFn]; rfl
  have g0 := ln ▸ (header_facts hx named).2
  obtain ⟨_, t1, a1, rfl, b1, c1⟩ := t_recv (U := U) (r := 0) (List.replicate (4 + c.hw) 0) List.length_replicate
    ⟨⟨byte c x, none, 0, x.known named⟩, List.replicate (4 + c.hw) 0 ++ ws, fun _ _ => none, fun _ => none⟩ ws rfl rfl
  obtain ⟨t', -, h⟩ := h U (fun _ _ => rfl) t1 b1 c1
  refine ⟨fun i => some (Flat3.Live.hash U i.2), (x.header named, List.replicate (4 + c.hw) 0 ++ ws), ?_⟩
  obtain ⟨-, -, -, eb, ek⟩ := seen_eq (c := c) hx.1 named
  unfold verify
  rw [if_pos ⟨hx.1, hx.2.2.2.2.2.2⟩]
  refine ⟨0, rfl, ends_then ?_ (ends_keyed _ _ _ (zero_of_register U _ 23 0))⟩
  refine ⟨0, rfl, ?_⟩
  unfold checked
  simp only [eb, ek, hy, Option.elim_some]
  refine ⟨0, rfl, ?_⟩
  beta_reduce
  rw [if_pos ⟨tests_of hx ln, rfl⟩, g0]
  refine ⟨U 0, rfl, ends_keyed _ _ _ (Flat3.ends_bind'.2 ⟨some ((), t'), yields_bind.2 ⟨_, t1, a1, ?_⟩, by simp [Outer.Ends, pure]⟩)⟩
  refine (congrArg (fun z => Yields _ (playOn _ _ _ _ _ z) t1 () t') (funext₂ fun i j => ?_)).mpr h
  split
  · beta_reduce
    rw [show 9 + j.val = 1 + (8 + j) by omega, List.getD_eq_getElem?_getD, ← List.getElem?_drop,
      ← List.getElem?_take_of_lt (show 8 + j.val < 8 + c.hw from Nat.add_lt_add_left j.2 8), g0, ← List.getD_eq_getElem?_getD,
      List.getD_append_right _ _ _ _ (by simp)]
    simp
  · exact zeros_getD _ _

end Live

open Aggregate.Registered.Live Aggregate.Flat.Live in
theorem accepts : Accepts three ∧ Accepts one :=
  ⟨accepts_of three_good Reader.Wit.e4_zero (by unfold Room; decide +kernel),
    accepts_of one_good (by show of3 0 = 0; simp [of3, Fields.word]) (by unfold Room; decide +kernel)⟩

end Aggregate.Registered
