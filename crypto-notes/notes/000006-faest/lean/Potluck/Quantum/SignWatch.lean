import Potluck.Quantum.SignGuard
import Potluck.Quantum.SignCorrect
import Faest.Proof.SanityWin
import Faest.Proof.Padm
import Faest.QProof.HopChalEv
/-! Watching `H₃` for the key costs a factor `q + 1` (semi-classical one-way to hiding). -/
namespace Faest.Quantum.Sign
open Prog hiding pure bind
open Single.Detach (body q3 Det Other det_body det_digest det_finish det_preSign det_verify)
open Ctx (tg hasTag)
variable {C : Ctx} {m d : Nat} {α : Type}

def graph (H : Fn m) (l : List Query) : Cache m := l.map fun q => (q, H q)

theorem graph_lookup (H : Fn m) (l q) : (graph H l).lookup q = if q ∈ l then some (H q) else none := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    by_cases e : q = x
    · subst e; simp [graph]
    · exact (lookup_cons_ne e _ _).trans (ih.trans (by simp [e]))

theorem graph_val (H : Fn m) {p : Prog (RO m) α} (h : NoCoin p) : ∃ l : List Query, ∀ l', l ⊆ l' → evalIn (graph H l') p = some (val H p) := by
  induction p with
  | pure a => exact ⟨[], fun _ _ => rfl⟩
  | unif n k ih => exact h.elim
  | query q k ih =>
    obtain ⟨l, e⟩ := ih (H q) (h _)
    refine ⟨q :: l, fun l' s => ?_⟩
    show evalIn _ ((ask (S := RO m) q).bind k) = _
    rw [evalIn_bind, evalIn_ask, graph_lookup, ite_eq_left (s List.mem_cons_self)]
    exact e l' (List.cons_subset.1 s).2

/-- Every input of the grinding loop has an admissible counter. -/
def Lucky (C : Ctx) (H : Fn C.P.M) : Prop := ∀ x : C.Ch2 × Vector C.K 7 × C.Mu, val H (C.challenge x.1 x.2.1 x.2.2) ≠ none

theorem miss (H0 : Fn C.P.M) (n) : ∀ c, (C.sampleUntil n).ev H0 (fun l => ind (found c l = none)) = (1 - C.padm) ^ n := by
  induction n with
  | zero => exact fun _ => (ind_true rfl).trans (Rat.pow_zero _).symm
  | succ n ih =>
    intro c
    have e : C.padm = avg fun y : C.Ans => ind (C.admissible (y.setWidth _) = true) :=
      (Reg.setWidth (by unfold Params.M; omega) fun ch : C.Key => ind (C.admissible ch = true)).symm
    rw [Rat.pow_succ]; generalize (1 - C.padm) ^ n = z at ih ⊢
    rw [show z * (1 - C.padm) = z + -z * C.padm by grind, e, ← avg_mul_left, Ctx.sampleUntil, ev_bind, ev_bits]
    refine Eq.trans (avg_congr fun y => ?_) ((avg_add (fun _ => z)
      fun y : C.Ans => -z * ind (C.admissible (y.setWidth _) = true)).trans (by rw [avg_const]))
    by_cases h : C.admissible (y.setWidth _) = true
    · simp only [ite_eq_left h, ev_pure, found]; rw [ind_true h, ind_false (by simp)]; grind
    · simp only [ite_eq_right h, ev_bind, ev_pure, found, ih]; rw [ind_false h]; grind

theorem unlucky {L} (hL : Covers L (12 * C.P.lam + 96)) (H0) :
    Es L (fun H => ind (¬ Lucky C H)) H0 ≤ card (C.Ch2 × Vector C.K 7 × C.Mu) * (1 - C.padm) ^ 2 ^ 32 := by
  unfold Lucky Ctx.challenge
  generalize hn : 2 ^ 32 = n
  refine Rat.le_trans (Es_mono fun H => Rat.le_trans (ind_mono fun h => ?_) (ind_exists_le Enum.elems
    fun x : C.Ch2 × Vector C.K 7 × C.Mu => val H (C.grind' x.1 x.2.1.toList x.2.2 n 0) = none)) ?_
  · obtain ⟨x, h⟩ := Classical.not_forall.1 h; exact ⟨x, Enum.complete x, Classical.not_not.1 h⟩
  rw [Es_lsum]
  refine lsum_le_length_mul fun x _ => ?_
  have := grind_resample x.1 x.2.1 x.2.2 (L := L) (fun c => hL _ (by simp [pt, Ctx.z3']; omega)) H0 n 0 (by omega) fun r _ => ind (r = none)
  simp only [Es_const, miss, ev_noCoin (det_noCoin (Single.Detach.det_grind ..))] at this
  rw [this]; exact Rat.le_refl

theorem rarely_unlucky (s T b L) (hL : Covers L (12 * (faest s T b).P.lam + 96)) :
    E0 L (fun H => ind (¬ Lucky (faest s T b) H)) ≤ 1 / 2 ^ (2 * (faest s T b).P.lam) := by
  refine Rat.le_trans (Rat.le_trans (unlucky hL _) (Rat.mul_le_mul_of_nonneg_left (padm_pow_le s T b) Rat.natCast_nonneg)) ?_
  rw [card_prod, card_prod, card_vector, card_bitVec, card_bitVec, card_gf, show (faest s T b).P = s.params from rfl]
  clear hL T
  cases s <;> decide +kernel

theorem grind_table (ch2 : C.Ch2) (a mu) (G : Fn C.P.M) (n c) (hc : c + n ≤ 2 ^ 32) :
    All (fun l => found c l ≠ none → val (ovr ((tbl ch2 a mu c l).lookup ·) G) (C.grind' ch2 a.toList mu n c) ≠ none)
      (C.sampleUntil (S := C.O) n) := by
  induction n generalizing c with
  | zero => exact fun h => absurd rfl h
  | succ n ih =>
    have e : ∀ y l, ovr ((tbl ch2 a mu c (y :: l)).lookup ·) G =
        upd (ovr ((tbl ch2 a mu (c + 1) l).lookup ·) G) (pt ch2 a mu c) y := fun y l => by
      funext q
      show (((pt ch2 a mu c, y) :: tbl ch2 a mu (c + 1) l).lookup q).getD _ = _
      by_cases h : q = pt ch2 a mu c
      · subst h; rw [lookup_cons_self, upd_same]; rfl
      · rw [lookup_cons_ne h, upd_ne _ _ h]; rfl
    have v : ∀ (H : Fn C.P.M), val H (C.grind' ch2 a.toList mu (n + 1) c) = if C.admissible ((H (pt ch2 a mu c)).setWidth _) then
        some ((H (pt ch2 a mu c)).setWidth _, BitVec.ofNat 32 c) else val H (C.grind' ch2 a.toList mu n (c + 1)) := fun H => by
      rw [Ctx.grind', val_bind]
      show val H (if C.admissible ((H (pt ch2 a mu c)).setWidth _) then _ else _) = _
      split <;> rfl
    rw [Ctx.sampleUntil, all_bind]
    refine all_of_forall (fun y => ?_) _
    split <;> rename_i h
    · intro _; rw [v, e, upd_same, ite_eq_left h]; exact nofun
    · refine (ih (c + 1) (by omega)).bind fun l hl f => ?_
      rw [found, ite_eq_right h] at f
      rw [v, e, upd_same, ite_eq_right h, HC.val_agree (T := (· = pt ch2 a mu c)) (H' := ovr ((tbl ch2 a mu (c + 1) l).lookup ·) G)
        (grind_avoids _ _ _ _ _ fun j h1 h2 => decide_eq_false fun e => ?_) fun q hq => upd_ne _ _ (by simpa using hq)]
      · exact hl f
      · have := ofNat32_inj (a := j) (b := c) (by omega) (by omega) (append_toBits_inj (congrArg Query.inp e)).2
        omega

theorem pt_inj {ch2 ch2' : C.Ch2} {a a' mu mu' c c'} (h : pt ch2 a mu c = pt ch2' a' mu' c') : (ch2, a, mu) = (ch2', a', mu') := by
  obtain ⟨rfl, rfl⟩ := block_inj (block_pt ch2 a mu c) (h ▸ block_pt ch2' a' mu' c')
  have := (append_toBits_inj (congrArg Query.inp h)).1
  rw [toBits_injective (List.append_cancel_left this)]

theorem lucky_table {G : Fn C.P.M} (h : Lucky C G) (ch2 : C.Ch2) (a mu) :
    All (fun l => found 0 l ≠ none → Lucky C (ovr ((tbl ch2 a mu 0 l).lookup ·) G)) (C.sampleUntil (S := C.O) (2 ^ 32)) := by
  classical
  have t := grind_table ch2 a mu G (2 ^ 32) 0 (by omega)
  unfold Lucky Ctx.challenge at *
  generalize 2 ^ 32 = n at *
  refine t.mono fun l hl f x => ?_
  by_cases e : x = (ch2, a, mu)
  · subst e; exact hl f
  · rw [HC.val_agree (T := fun q => decide (∃ c, pt ch2 a mu c = q)) (H' := G)
      (grind_avoids _ _ _ _ _ fun j _ _ => decide_eq_false fun ⟨c, k⟩ => e (pt_inj k).symm)
      fun q hq => by simp only [ovr, tbl_lookup _ _ _ fun c k => of_decide_eq_false hq ⟨c, k⟩]; rfl]
    exact h x

variable (strong : Bool) (k : C.Key) (pk : PK C.P)

theorem det_forge (len key) : Det Other (forge C pk len key) :=
  (det_digest ..).bind fun _ => (det_preSign ..).bind fun _ => (det_finish ..).bind fun _ => trivial

theorem ev_via (H sg ss s) (p : Prog C.O α) (f) :
    ((viaRO C p).simulate (serve pk sg ss) s).ev H f = p.ev (seen s H) fun a => f (a, s) := by
  induction p with
  | pure a => rfl
  | unif n k ih => exact avg_congr ih
  | query q k ih =>
    show (((askOver C (s.prog.lookup ·) q).bind fun a => .pure (a, s)).bind fun r =>
      (viaRO C (k r.1)).simulate (serve pk sg ss) r.2).ev H f = _
    simp only [ev_bind, ev_askOver, ev_pure]
    exact ih _

theorem forge_wins (hC : C.OK) {H0 sg ss} {s : Live C} (hH : Lucky C (seen s H0)) {key} (hk : C.validKey pk key = true) {len}
    (hs : ∀ e ∈ s.signed, e.1.length ≤ len) (χ : QState d) :
    (worldOn strong pk sg ss (.ofProg (viaRO C (forge C pk len key))) s).run H0 χ b2r = qnorm χ := by
  simp only [worldOn, QProg.simulate_ofProg, run_bind, runK_ofProg, run_ofProg, ev_via, wins, ev_bind, ev_pure,
    ev_lift (ev_askOver _ H0)]
  rw [show ovr (s.prog.lookup ·) H0 = seen s H0 from rfl]
  generalize seen s H0 = H at hH
  simp only [forge, ev_bind, ev_pure, ev_digest, ev_noCoin (det_noCoin (det_preSign ..)), ev_noCoin (det_noCoin (det_finish ..))]
  have fresh : ∀ σ, C.isFresh strong s.signed (List.replicate (len + 1) false) σ = true := fun σ => by
    simp only [Ctx.isFresh, Bool.not_eq_true', List.any_eq_false, Bool.and_eq_true, beq_iff_eq]
    intro e he h; have := hs e he; rw [h.1, List.length_replicate] at this; omega
  generalize List.replicate (len + 1) false = msg at fresh
  obtain ⟨l2, h2⟩ := graph_val H (det_noCoin (det_preSign key pk 0 0))
  generalize val H (C.preSign key pk 0 0) = p at h2
  obtain ⟨l1, h1⟩ := graph_val H (det_noCoin (det_digest pk msg))
  obtain ⟨l3, h3⟩ := graph_val H (det_noCoin (det_finish p (muOf pk H msg)))
  obtain ⟨σ, e⟩ : ∃ σ, val H (C.finish p (muOf pk H msg)) = some σ := by
    obtain ⟨x, e⟩ := Option.ne_none_iff_exists'.1 (hH (p.pub.ch2, p.a, muOf pk H msg))
    dsimp only at e
    simp only [Ctx.finish, bind_eq, pure_eq, val_bind, e]; exact ⟨_, rfl⟩
  rw [e] at h3 ⊢
  obtain ⟨l4, h4⟩ := graph_val H (det_noCoin (det_verify pk msg σ))
  have ok := finish_verify hC hk (mu := muOf pk H msg) (h1 (l1 ++ l2 ++ l3 ++ l4) fun _ h => by simp [h])
    (h2 _ fun _ h => by simp [h]) (h3 _ fun _ h => by simp [h])
  rw [h4 _ fun _ h => by simp [h]] at ok
  simp only [Option.map_some, Option.getD_some, verifyBits_toBits, ev_noCoin (det_noCoin (det_verify ..)), Option.some.inj ok, fresh]
  exact Rat.one_mul _

theorem read_wins (H s sg ss) (f : Fin d → C.Key) (n) (g : Bits → QProg C.PreSig C.P.M d (Bits × Bits)) (ψ : QState d)
    (h : ∀ w, ψ w ≠ 0 → ∀ χ, (worldOn strong pk sg ss (g ((List.range n).map (f w).getLsbD)) s).run H χ b2r = qnorm χ) :
    (worldOn strong pk sg ss (readBits C f n g) s).run H ψ b2r = qnorm ψ := by
  induction n generalizing g ψ with
  | zero =>
    by_cases e : ∃ w, ψ w ≠ 0
    · obtain ⟨w, e⟩ := e; exact h w e ψ
    · refine Rat.le_antisymm ((run_QF H _ b2r_range).le ψ) ?_
      rw [show ψ = fun _ => 0 from funext fun w => Classical.not_not.1 fun h => e ⟨w, h⟩, qnorm_zero]
      exact (run_QF H _ b2r_range).nonneg _
  | succ n ih =>
    have := fun b => ih (fun l => g (l ++ [b])) (cut (fun w => (f w).getLsbD n) b ψ) fun w e => by
      unfold cut at e; split at e
      · rename_i hb; have := h w e; rwa [List.range_succ, List.map_append, List.map_singleton, show (f w).getLsbD n = b from hb] at this
      · exact absurd rfl e
    rw [← qnorm_cut (fun w => (f w).getLsbD n), ← this, ← this]; rfl

theorem signed_len (sg ss q) {s : Live C} {len} (hs : ∀ e ∈ s.signed, e.1.length ≤ len) :
    All (fun r => ∀ e ∈ r.2.signed, e.1.length ≤ max len (lengthOfCall C q)) (serve pk sg ss q s) := by
  have a : ∀ n, ∀ e ∈ s.signed, e.1.length ≤ max len n := fun n e h => by have := hs e h; omega
  have b : ∀ (msg : Bits) σ, ∀ e ∈ (msg, σ) :: s.signed, e.1.length ≤ max len msg.length := fun msg σ =>
    List.forall_mem_cons.2 ⟨Nat.le_max_right .., a _⟩
  cases q <;> simp only [serve, oracles, all_bind, all_pure]
  · exact all_of_forall (fun _ => a _) _
  · exact all_of_forall (fun _ => b _ _) _
  · exact a _
  · split <;> simp only [all_bind, all_pure]
    · exact a _
    · exact all_of_forall (fun _ => all_of_forall (fun _ => b _ _) _) _

/-- The chance that a session still to be finished finds no counter. -/
noncomputable def risk (n : Nat) (s : Live C) : Rat := ((List.range n).countP (· ∉ s.used) : Nat) * (1 - C.padm) ^ 2 ^ 32

theorem fail_nonneg : 0 ≤ (1 - C.padm) ^ 2 ^ 32 := by
  rw [← miss (fun _ => 0) _ 0]; exact ev_nonneg _ _ fun _ => ind_nonneg _

theorem risk_nonneg (n) (s : Live C) : 0 ≤ risk n s := Rat.mul_nonneg Rat.natCast_nonneg fail_nonneg

theorem stay_lucky (ps : List C.Presig) (q) {s : Live C} {H} (h : Lucky C (seen s H)) :
    (serve pk (realSigner k pk) (ps.map (session C true)) q s).ev H
      (fun r => ind (¬ Lucky C (seen r.2 H)) + risk ps.length r.2) ≤ risk ps.length s := by
  have same : ind (¬ Lucky C (seen s H)) + risk ps.length s ≤ risk ps.length s := by
    rw [ind_false (not_not_intro h), Rat.zero_add]; exact Rat.le_refl
  cases q with
  | ro x => simp only [serve, oracles, ev_bind, ev_pure, ev_const]; exact same
  | pre => exact same
  | sign msg ρ => simp only [serve, realSigner, through, lift_bind, lift_pure, ev_bind, ev_pure]; exact ev_le _ _ fun _ => same
  | fin j msg =>
    simp only [serve, oracles]
    split
    · exact same
    rename_i x hx
    obtain ⟨h1, h2⟩ := Option.ite_none_right_eq_some.1 hx
    rw [List.getElem?_map] at h2
    obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 h2
    simp only [ev_bind, ev_pure, ev_digest, Setup.ev_session_true p _ H H]
    refine Rat.le_trans (ev_mono_on (lucky_table h p.pub.ch2 p.a (muOf pk H msg))
      (g := fun l => ind (found 0 l = none) + risk ps.length { s with used := j :: s.used }) fun l hl => ?_) ?_
    · refine Rat.add_le_add_right.2 (ind_mono fun n => Classical.byContradiction fun f => n ?_)
      refine Eq.mp (congrArg (Lucky C) (funext fun q => ?_)) (hl f)
      simp only [seen, ovr, List.lookup_append]; cases List.lookup q (tbl ..) <;> rfl
    · rw [ev_add, ev_const, miss]
      have := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.2
        (Count.unused_lt h1.2 (List.getElem?_eq_some_iff.1 hp).1)) (fail_nonneg (C := C))
      rw [Rat.natCast_add, Rat.add_mul, show ((1 : Nat) : Rat) = 1 from rfl, Rat.one_mul, Rat.add_comm] at this
      exact this

theorem watch_le (hC : C.OK) {H} (ps : List C.Presig) {B : Run C d} {n : Nat}
    (hB : B.AtMost (Ctx.PreQ.isRO .H3) (·.tag = .H3) n) {s : Live C} (hH : Lucky C (seen s H)) {len}
    (hs : ∀ e ∈ s.signed, e.1.length ≤ len) (ψ) :
    (worldOn strong pk (realSigner k pk) (ps.map (session C true)) B s).run H ψ b2r ≤ (n + 1) *
      ((worldOn strong pk (realSigner k pk) (ps.map (session C true)) (watch C pk B len) s).run H ψ b2r + risk ps.length s * qnorm ψ) := by
  have step := fun q s h => stay_lucky k pk ps q (s := s) (H := H) h
  generalize realSigner k pk = sg at *
  generalize ps.map (session C true) = ss at *
  generalize ps.length = N at *
  have qf := fun (B : Run C d) s => run_QF H (worldOn strong pk sg ss B s) b2r_range
  have rk := fun s (ψ : QState d) => Rat.mul_nonneg (risk_nonneg (C := C) N s) (qnorm_nonneg ψ)
  have more : ∀ (n : Nat) {x y z : Rat}, x ≤ y → 0 ≤ y → 0 ≤ z → x ≤ (n + 1) * (y + z) := fun n x y z _ h k => by
    have := Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) (Rat.add_nonneg h k); clear qf rk step; grind
  have n0 : ∀ n : Nat, (0 : Rat) ≤ n + 1 := fun n => Rat.add_nonneg Rat.natCast_nonneg (by decide)
  induction B generalizing n s len ψ with
  | pure a => exact more n Rat.le_refl ((qf _ s).nonneg ψ) (rk ..)
  | unif j f ih => exact Rat.le_trans (avg_mono fun i => ih i (hB i) hH hs ψ) (by rw [avg_mul_left, avg_add, avg_const]; exact Rat.le_refl)
  | gate U hU f ih =>
    exact Rat.le_trans (ih hB hH hs _) (Rat.mul_le_mul_of_nonneg_left
      (Rat.add_le_add_left.2 (Rat.mul_le_mul_of_nonneg_left (hU ψ) (risk_nonneg ..))) (n0 n))
  | measure b f ih =>
    refine Rat.le_trans (Rat.le_trans (Rat.add_le_add_right.2 (ih true (hB _) hH hs (cut b true ψ)))
      (Rat.add_le_add_left.2 (ih false (hB _) hH hs (cut b false ψ)))) ?_
    have ar : ∀ c a x b y r : Rat, c * (a + r * x) + c * (b + r * y) ≤ c * (a + b + r * (x + y)) := by clear ih step qf rk more; grind
    rw [← qnorm_cut b ψ]; exact ar ..
  | query q f ih =>
    rw [watch]; split
    · rename_i key e
      have hk : C.validKey pk key = true := by
        cases q <;> simp only [keyOfCall, reduceCtorEq, Option.ite_none_right_eq_some, Option.some.injEq] at e
        exact e.2 ▸ (hasKey_iff.1 e.1).2
      rw [forge_wins strong pk hC hH hk hs]
      exact more n ((qf _ s).le ψ) (qnorm_nonneg _) (rk ..)
    · refine Rat.le_trans (b := (serve pk sg ss q s).ev H fun r => (n + 1) *
        ((worldOn strong pk sg ss (watch C pk (f r.1) (max len (lengthOfCall C q))) r.2).run H ψ b2r +
          (ind (¬ Lucky C (seen r.2 H)) + risk N r.2) * qnorm ψ)) ?_ ?_
      · simp only [worldOn, QProg.simulate, QProg.bind_assoc, QProg.run, runK_ofProg_bind]
        refine ev_mono_on (signed_len pk sg ss q hs) fun r hr => ?_
        by_cases l : Lucky C (seen r.2 H)
        · rw [ind_false (not_not_intro l), Rat.zero_add]
          exact ih r.1 (((QProg.atMost_query.1 hB).2 _).mono (by split <;> omega)) l hr ψ
        · rw [ind_true l, Rat.add_mul 1, Rat.one_mul, ← Rat.add_assoc]
          refine more n (Rat.le_trans ((qf (f r.1) r.2).le ψ) ?_) (Rat.add_nonneg ((qf _ r.2).nonneg ψ) (qnorm_nonneg _)) (rk ..)
          have ar : ∀ {a b : Rat}, 0 ≤ a → b ≤ a + b := by clear ih step qf rk more; grind
          exact ar ((qf _ r.2).nonneg ψ)
      · rw [ev_mul_left, ev_add, ev_mul_right]
        refine Rat.mul_le_mul_of_nonneg_left (Rat.le_trans (Rat.add_le_add_left.2
          (Rat.mul_le_mul_of_nonneg_right (step q s hH) (qnorm_nonneg ψ))) (Rat.add_le_add_right.2 ?_)) (n0 n)
        simp only [worldOn, QProg.simulate, QProg.bind_assoc, QProg.run, runK_ofProg_bind]; exact Rat.le_refl
  | qquery x put hk f ih =>
    obtain ⟨a, b⟩ := QProg.atMost_qquery.1 hB
    let hit (w) := hasKey C pk (x w)
    have e : (worldOn strong pk sg ss (watch C pk (.qquery x put hk f) len) s).run H ψ b2r = qnorm (cut hit true ψ) +
        (worldOn strong pk sg ss (watch C pk f len) s).run H (answer (seen s H) x put (cut hit false ψ)) b2r := by
      rw [← read_wins strong pk H s sg ss (fun w => keyIn C (x w)) C.P.lam (fun l => .ofProg (viaRO C (forge C pk len (ofBits _ l))))
        (cut hit true ψ) fun w e χ => forge_wins strong pk hC hH (by
          rw [← toBits, ofBits_toBits]; exact (hasKey_iff.1 (Classical.byContradiction fun h => e (ite_eq_right h))).2) hs χ,
        show answer (seen s H) x put (cut hit false ψ) =
          answer (seen s H) (fun w => if hasKey C pk (x w) then ⟨.H3, []⟩ else x w) put (cut hit false ψ) from
          funext fun w => by simp only [answer, cut, hit, (hk _ w).1]; cases hasKey C pk (x w) <;> rfl]
      rfl
    rw [e]
    show (worldOn strong pk sg ss f s).run H (answer (seen s H) x put ψ) b2r ≤ _
    have i := ih b hH hs (answer (seen s H) x put (cut hit false ψ))
    have c : risk N s * qnorm (answer (seen s H) x put (cut hit false ψ)) ≤ risk N s * qnorm ψ := by
      refine Rat.mul_le_mul_of_nonneg_left ?_ (risk_nonneg ..)
      rw [show qnorm (answer _ x put _) = _ from qnorm_put hk _ _, ← qnorm_cut hit ψ]
      have := qnorm_nonneg (cut hit true ψ); clear ih e i qf more rk step; grind
    replace i := Rat.le_trans i (Rat.mul_le_mul_of_nonneg_left (Rat.add_le_add_left.2 c) (n0 _))
    rw [Rat.add_assoc]
    by_cases ht : QProg.touches (·.tag = .H3) x = true
    · obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by have := a ht; omega⟩
      rw [ite_eq_left ht, Nat.add_sub_cancel] at i
      have j0 : (0 : Rat) < j + 1 := by have := Rat.natCast_nonneg (a := j); clear ih e i qf more rk step c; grind
      have t := (qf f s).close (answer (seen s H) x put ψ) (answer (seen s H) x put (cut hit false ψ)) _ (one_div_pos j0)
      rw [show qnorm (qsub (answer _ x put ψ) _) = _ from dist_answer hk _ _ _, dist2,
        show qsub ψ (cut hit false ψ) = cut hit true ψ from funext fun w => by
          simp only [qsub, cut]; cases hit w <;> simp [Rat.sub_self, Rat.sub_eq_add_neg]] at t
      have arith : ∀ {r u v w z : Rat}, 0 < r → u ≤ (1 + 1 / r) * v + (1 + 1 / (1 / r)) * (1 * 1 * z) → v ≤ r * w → u ≤ (r + 1) * (z + w) := by
        clear ih e i t qf more rk step c
        intro r u v w z h0 h1 h2
        have := Rat.mul_le_mul_of_nonneg_left h2 (Rat.le_of_lt (one_div_pos h0))
        rw [show 1 / (1 / r) = r by grind] at h1
        rw [show 1 / r * (r * w) = w by grind] at this
        generalize 1 / r = y at *; grind
      rw [Rat.natCast_add]; exact arith j0 t i
    · rw [ite_eq_right ht] at i
      rw [show cut hit false ψ = ψ from funext fun w => ite_eq_left (by simp only [hit, hasKey, untouched ht w, Bool.false_and])] at i ⊢
      refine Rat.le_trans i (Rat.mul_le_mul_of_nonneg_left ?_ (n0 _))
      have := qnorm_nonneg (cut hit true ψ); clear ih e i qf more rk step c; grind

theorem watch_hop {q3 qp : Nat} (s T b) (hT : (faest s T b).TablesOK) (k pk) {B : Run (faest s T b) d}
    (h3 : B.AtMost (Ctx.PreQ.isRO .H3) (·.tag = .H3) q3) (hp : qp ≤ 2 ^ 64) :
    probQROM (world strong k pk (realSigner k pk) qp B) ≤
      (q3 + 1) * (probQROM (world strong k pk (realSigner k pk) qp (watch _ pk B 0)) + 1 / 2 ^ (faest s T b).P.lam) := by
  have hC := faest_OK s T b hT
  have hδ := rarely_unlucky s T b
  have hf : 1 / 2 ^ (2 * (faest s T b).P.lam) + qp * (1 - (faest s T b).padm) ^ 2 ^ 32 ≤ (1 : Rat) / 2 ^ (faest s T b).P.lam := by
    refine Rat.le_trans (Rat.add_le_add_left.2 (mul_le_mul' (Rat.natCast_le_natCast.2 hp) (padm_pow_le s T b) fail_nonneg Rat.natCast_nonneg)) ?_
    rw [show (faest s T b).P = s.params from rfl]; clear hδ hC hT h3 B pk k T
    cases s <;> decide +kernel
  generalize faest s T b = C at *
  obtain ⟨L, -, hL, w, w'⟩ := exists_list (world strong k pk (realSigner k pk) qp B)
    (world strong k pk (realSigner k pk) qp (watch _ pk B 0)) (12 * C.P.lam + 96)
  have n0 : (0 : Rat) ≤ q3 + 1 := Rat.add_nonneg Rat.natCast_nonneg (by decide)
  have f0 := Rat.mul_nonneg (Rat.natCast_nonneg (a := qp)) (fail_nonneg (C := C))
  refine Rat.le_trans ?_ (Rat.mul_le_mul_of_nonneg_left (Rat.add_le_add_left.2 (Rat.le_trans (Rat.add_le_add_right.2 (hδ L hL)) hf)) n0)
  rw [probQROM_eq w, probQROM_eq w', E0, E0, E0, ← Es_const L (qp * _) fun _ => 0, ← Es_add, ← Es_add, ← Es_mul_left]
  refine Es_mono fun H => ?_
  by_cases h : Lucky C H
  · rw [ind_false (not_not_intro h), Rat.zero_add]
    simp only [world, QProg.run, runK_ofProg_bind]
    rw [← ev_const H (vec (C.freshPresig k pk) qp) (qp * _), ← ev_add, ← ev_mul_left]
    refine ev_mono _ _ fun ps => Rat.le_trans (watch_le strong k pk hC ps.toList h3 (s := {}) h (by simp) _)
      (Rat.mul_le_mul_of_nonneg_left (Rat.add_le_add_left.2 ?_) n0)
    have := Rat.mul_le_mul_of_nonneg_left (qnorm_init_le d) (risk_nonneg ps.toList.length ({} : Live C))
    rw [Rat.mul_one] at this
    refine Rat.le_trans this ?_
    simp [risk]
  · rw [ind_true h]
    have ar : ∀ {x n y z : Rat}, x ≤ 1 → 0 ≤ n → 0 ≤ y → 0 ≤ z → x ≤ (n + 1) * (y + (1 + z)) := by
      clear hf hδ f0 n0 w w'
      intro x n y z _ a b c
      have := Rat.mul_nonneg a (Rat.add_nonneg b c); grind
    exact ar (Rat.le_trans ((run_QF H _ b2r_range).le _) (qnorm_init_le _)) Rat.natCast_nonneg ((run_QF H _ b2r_range).nonneg _) f0

/-! ### Without such queries, the signer's values of `H₃` are fresh -/

theorem watch_avoids {V : Query → Bool} (hV : ∀ q, V q = true → hasKey C pk q = true) (h0 : V ⟨.H3, []⟩ = false)
    (B : QProg C.PreSig C.P.M d (Bits × Bits)) (len) : (watch C pk B len).AtMost (hits V) V 0 := by
  have hf : ∀ len key, (QProg.ofProg (viaRO C (forge C pk len key)) : QProg _ C.P.M d _).AtMost (hits V) V 0 := fun _ _ =>
    QProg.atMost_ofProg (via_count (V := V) (fun _ => rfl) (det_zero (fun q h => Bool.eq_false_iff.2 fun e => h.1 (hasKey_iff.1 (hV q e)).1) (det_forge ..)))
  induction B generalizing len with
  | pure a => trivial
  | unif _ k ih => exact fun i => ih i len
  | gate U _ k ih => exact ih len
  | measure b k ih => exact fun r => ih r len
  | query q k ih =>
    rw [watch]; split
    · exact hf ..
    · rename_i e
      refine QProg.atMost_query.2 ⟨fun h => ?_, fun r => (ih r _).mono (Nat.zero_le _)⟩
      cases q <;> simp only [hits, Bool.false_eq_true] at h
      simp [keyOfCall, hV _ h] at e
  | qquery x put _ k ih =>
    intro r; cases r
    · refine QProg.atMost_qquery.2 ⟨fun h => ?_, (ih _).mono (Nat.zero_le _)⟩
      obtain ⟨w, -, h⟩ := List.any_eq_true.1 h
      dsimp only at h; split at h
      · rw [h0] at h; cases h
      · exact absurd (hV _ h) ‹_›
    · exact read_count _ _ fun _ => hf ..

theorem memo_up (b) (p : Prog C.O α) (f : α → QProg (KS C) C.P.M d Bool) (tb) :
    memo b ((QProg.ofProg (up p)).bind f) tb = (QProg.ofProg (up p)).bind fun a => memo b (f a) tb := by
  induction p with
  | pure a => rfl
  | unif n k ih => exact congrArg (QProg.unif n) (funext ih)
  | query q k ih => exact congrArg (QProg.query (S := KS C) (.inl q)) (funext ih)

theorem memo_idle (ss) {B : Run C d} {l} (h : Once B l) (g : Guard C) (tb : List (Req C × Coin C))
    (hg : ∀ mu ρ c, tb.lookup (mu, ρ) = some c → ∃ msg, (msg, mu) ∈ g.seen ∧ (msg, ρ) ∈ l) :
    memo true (guardedOn strong k pk ss B g) tb = guardedOn strong k pk ss B g := by
  induction B generalizing l g tb with
  | pure a =>
    simp only [guardedOn, QProg.simulate, QProg.bind]; split
    · rfl
    · rw [← QProg.bind_pure (.ofProg _), memo_up]; rfl
  | unif n f ih => exact congrArg (QProg.unif n) (funext fun i => ih i (h i) g tb hg)
  | gate U hU f ih => exact congrArg (QProg.gate U hU) (ih h g tb hg)
  | measure b f ih => exact congrArg (QProg.measure b) (funext fun r => ih r (h r) g tb hg)
  | qquery x put hk f ih => exact congrArg (QProg.qquery x _ _) (ih h g tb hg)
  | query q f ih =>
    cases q <;> simp only [guardedOn, QProg.simulate, coinOr, QProg.ofProg_bind, QProg.bind_assoc, memo_up] at ih ⊢
    case sign msg ρ =>
      refine congrArg _ (funext fun mu => ?_)
      split
      · exact ih none (l := (msg, ρ) :: l) (h.2 _) { g with bad := true } tb fun a b c e =>
          (hg a b c e).imp fun _ k => ⟨k.1, List.mem_cons_of_mem _ k.2⟩
      rename_i free
      have miss : tb.lookup (mu, ρ) = none := Option.eq_none_iff_forall_ne_some.2 fun c e => by
        obtain ⟨m, a, b⟩ := hg _ _ c e
        simp only [Bool.or_eq_true, not_or, List.any_eq_true, not_exists, not_and] at free
        have := free.2 _ a
        simp only [beq_self_eq_true, Bool.true_and, bne_iff_ne, ne_eq, Classical.not_not] at this
        exact h.1 (this ▸ b)
      simp only [QProg.ofProg_bind, QProg.bind_assoc]
      refine (memo_coin ..).trans ?_
      rw [miss]
      refine congrArg (QProg.query (S := KS C) (.inr (mu, ρ))) (funext fun c => ?_)
      simp only [QProg.ofProg, QProg.bind, memo_up]
      refine congrArg _ (funext fun σ => ih σ (h.2 σ) _ _ fun a b e k => ?_)
      by_cases x : (a, b) = (mu, ρ)
      · cases x; exact ⟨msg, List.mem_cons_self, List.mem_cons_self⟩
      · rw [ite_eq_left trivial, H3.lk_ne x] at k
        exact (hg a b e k).imp fun _ k => ⟨List.mem_cons_of_mem _ k.1, List.mem_cons_of_mem _ k.2⟩
    all_goals exact congrArg _ (funext fun r => ih r.1 (h _) { g with live := r.2 } tb hg)

theorem q3_len (x) : (q3 k pk x).inp.length ≤ 16 + C.P.nx + 4 * C.P.lam := by
  simp only [q3, List.length_append, toBits_length, Ctx.zH3_length]; split <;> omega

theorem private_hop {qp : Nat} {B : Run C d} (hk : C.validKey pk k = true) (h : Once B []) :
    probQROM (given (hashed k pk) (guarded strong k pk qp (watch C pk B 0))) ≤
      probQROM (given seeded (guarded strong k pk qp (watch C pk B 0))) := by
  classical
  let V (x : Query) : Bool := decide (∃ r, x = q3 k pk r)
  have hV : ∀ x, V x = true → hasKey C pk x = true := fun x h => by
    obtain ⟨r, rfl⟩ := of_decide_eq_true h
    refine hasKey_iff.2 ⟨rfl, ?_⟩
    rw [keyIn, q3, ← List.drop_drop, drop_toBits_append, Ctx.parse_zH3]; exact hk
  have off : ∀ x : Query, x.tag ≠ .H3 → V x = false := fun x h => Bool.eq_false_iff.2 fun e => h (hasKey_iff.1 (hV x e)).1
  rw [hop_private (V := V) (q3 k pk) (fun _ _ => Single.Detach.q3_inj) (fun r => decide_eq_true ⟨r, rfl⟩) (q3_len k pk)
    (fun H x a => val H (fromSeed x a)) (fun H G h => funext fun x => funext fun a => by
      simp only [fromSeed, ask, Prog.bind, val]; rw [h _ (off _ (by simp [q7]))]) (g' := seeded) (fun _ _ _ => rfl)
    (fun H x f => by simp only [seeded, ev_bind, ev_bits]; rfl)
    (guard_count strong k pk (fun x h => off x h.1) (fun _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl) (watch_avoids pk hV
      (decide_eq_false fun ⟨r, e⟩ => by have := congrArg (·.inp.length) e; simp [q3] at this; omega) _ _))]
  simp only [guarded, memo_up, fun ss => memo_idle strong k pk ss (watch_once pk h 0) {} [] nofun]
  exact Rat.le_refl

end Faest.Quantum.Sign
