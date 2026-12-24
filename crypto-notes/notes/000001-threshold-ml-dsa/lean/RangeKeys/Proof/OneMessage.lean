import RangeKeys.Proof.Once
import Common.Tools.Encoding
/-! # Two messages with one digest need a collision of `H` -/
noncomputable section
namespace RangeKeys.Digests
open Common Common.Hop ShortLived Once Classical Finset Function
open scoped ENNReal
variable {G : Setting} {E : Fin G.f ↪ Party G} {w : ℕ}

def Both (a : Rho × Mat) (s : State G) : Prop := ∃ κ l v r t κ' l' v' r' t', s.Approved κ l v r t ∧
  s.Approved κ' l' v' r' t' ∧ r.mu = r'.mu ∧ ¬ (r.msg = r'.msg ∧ (PK.of a t).encode = (PK.of a t').encode)
theorem two_of_few (hG : G.Fit E w) {e : Ending G} (i : Inv e.a e.s) (h : e.FewApprovals) : e.TwoMessages := by
  obtain ⟨κ, l, π, v, r, t, held, ht, few⟩ := h
  by_contra n
  refine few.not_ge ((hG.honest held.2.2).trans (card_le_card fun j hj => ?_))
  simp only [mem_filter, mem_univ, true_and] at hj ⊢
  obtain ⟨hj, -, r', hr, e1, -⟩ := hj
  obtain ⟨t', ht'⟩ := Option.ne_none_iff_exists'.1 ((i.proc κ j).req v (by simp [Option.mem_def.1 hr])).1
  exact ⟨hj, r', t', ⟨hr, ht'⟩, not_not.1 fun c => n ⟨κ, j, v, r', t', κ, l, v, r, t, ⟨hr, ht'⟩, ⟨held.2.1, ht⟩, e1, c⟩⟩
/-- The real game, won on two messages. -/
def twofold (G : Setting) : Verdict G := Game.on Point.law first steps fun _ u => pure (decide (Both u.1.1 u.2))
def watch : Point G → Bool | .h _ => true | _ => false
def mark : (z : Point G) → z.Ans → Bytes | .h _, o => take 64 o | _, _ => []
theorem chance_two (hG : G.Fit E w) (𝒜 : Adversary G) :
    chance 𝒜 (fun e => e.TwoMessages ∨ e.FewApprovals) ≤ (twofold G).chance 𝒜 := by
  have e0 : chance 𝒜 (fun e => e.TwoMessages ∨ e.FewApprovals) ≤ chance 𝒜 fun e => Both e.a e.s := by
    rw [chance, chance, lazy_map, lazy_map, ← mean_ind_true, ← mean_ind_true, mean_map, mean_map]
    refine ENNReal.toReal_mono (mean_ind_ne_top _ _) (mean_ind_mono _ fun e he h => h.elim id (two_of_few hG ?_))
    exact lazy_leaves _ (P := fun e => Inv e.a e.s)
      (leaves_any _ fun a => leaves_mono (play_inv 𝒜) fun e he => he.1 ▸ he.2) _ e he
  have e1 (p : O G (Ending G)) : lazy Point.law ((fun e => Both e.a e.s) <$> p) (fun _ => none) True =
      lazy Point.law ((fun e => decide (Both e.a e.s)) <$> p) (fun _ => none) true := by
    rw [lazy_map, lazy_map, PMF.map_apply, PMF.map_apply]
    exact tsum_congr fun e => by by_cases h : Both e.a e.s <;> simp [h]
  refine e0.trans ?_
  rw [chance, e1, twofold, chance_on]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  refine lazy_le_of_fixed _ fun g => le_of_eq ?_
  simp only [RangeKeys.game, play_eq, body, Hop.play, first, LawfulMonad.bind_assoc, pure_bind, _root_.map_bind,
    bind_map_left, Functor.map_map, Hop.fixed_bind]
  refine congrArg (fun p : PMF Bool => p true) (congrArg _ (funext fun a => congrArg _ (funext fun k => ?_)))
  rw [show steps = fun x (u : Once.Held G) => (fun r => (r.1, u.1, r.2)) <$> Once.step u.1 x u.2 from rfl, serve_const Once.step,
    Hop.fixed_map, PMF.bind_map, Common.via_serve]
  refine congrArg _ (funext fun r => ?_)
  rw [Hop.fixed_map]; exact PMF.map_const _ (decide (Both a r.2))

/-! ## The log holds the calls behind each digest -/
def SameReq (s s' : State G) : Prop := ∀ κ l, (s'.proc κ l).req = (s.proc κ l).req
theorem put_req {s : State G} {κ l} {p : Process G} (h : p.req = (s.proc κ l).req) : SameReq s (s.put κ l p) :=
  fun κ' l' => by
    rw [put_proc]; split
    · rename_i e; rw [e.1, e.2, h]
    · rfl
theorem act_req (s : State G) (κ l a) {x : Ask G} (hx : ∀ v msg sum, x ≠ .request v msg sum) :
    Leaves (fun r => SameReq s r.2) (act s κ l a x) := by
  have same : SameReq s s := fun _ _ => rfl
  cases x with
  | deal =>
    simp only [act]; split
    · exact same
    · exact leaves_any _ fun _ => leaves_any _ fun _ => same
  | take i =>
    simp only [act]; split
    · exact leaves_any _ fun _ => put_req rfl
    · exact same
  | give | echoDeal | echoPlan =>
    simp only [act]; show SameReq _ _; split
    · exact put_req rfl
    · exact same
  | spares | openKey | «open» =>
    simp only [act]; split
    · split
      · exact leaves_any _ fun _ => same
      · exact same
    · exact same
  | vouch =>
    simp only [act]; split
    · split
      · refine leaves_any _ fun o => ?_
        cases o with
        | none => exact same
        | some pad => exact put_req (s := s) rfl
      · exact same
    · exact same
  | request v msg sum => exact absurd rfl (hx v msg sum)
  | answer v ops =>
    simp only [act]; split
    · split
      · cases (s.proc κ l).known v with
        | some c => exact leaves_mono (respond_state ..) fun r hr => hr ▸ same
        | none =>
          refine leaves_any _ fun o => ?_
          cases o with
          | none => exact same
          | some pad =>
            refine leaves_any _ fun c => ?_
            split
            · exact leaves_mono (respond_state ..) fun r hr => hr ▸ put_req rfl
            · exact same
      · exact same
    · exact same
variable (g : (z : Point G) → z.Ans)
def short (x : Bytes) : Bytes := take 64 (g (.h x))
/-- The digest of the request comes from two calls of `H`, at points that meet `seen`. -/
def From (a : Rho × Mat) (seen : Point G → Prop) (s : State G) (κ : Fin G.U) (l : Party G) (r : Request G) : Prop :=
  ∃ t, (s.proc κ l).t = some t ∧ seen (.h (PK.of a t).encode) ∧ seen (.h (short g (PK.of a t).encode ++ r.msg)) ∧
    r.mu = short g (short g (PK.of a t).encode ++ r.msg)
theorem From.mono {a} {seen seen' : Point G → Prop} {s s' : State G} {κ l r} (h : From g a seen s κ l r)
    (e : ∀ x, seen (.h x) → seen' (.h x)) (le : s.Le s') : From g a seen' s' κ l r :=
  let ⟨t, h1, h2, h3, h4⟩ := h; ⟨t, (le.proc ..).t _ h1, e _ h2, e _ h3, h4⟩
theorem act_from (a : Rho × Mat) (s : State G) (κ l) (x : Ask G) (κ' l' u r) (p : O G (Option x.Value × State G))
    (hp : p = (act s κ l a x).via (real a.2)) (h : ((eval g p).2.proc κ' l').req u = some r) :
    (s.proc κ' l').req u = some r ∨ From g a (· ∈ asked g p) s κ' l' r := by
  by_cases hx : ∀ v msg sum, x ≠ .request v msg sum
  · exact .inl (by rw [← leaves_eval g (leaves_via (act_req s κ l a hx) _) κ' l', ← hp]; exact h)
  push Not at hx
  obtain ⟨v, msg, sum, rfl⟩ := hx
  simp only [act] at hp
  split at hp
  · rename_i π t _ ht
    split at hp
    · have ev : (eval g p).2 = s.put κ l { s.proc κ l with req := (update (s.proc κ l).req v
          (some ⟨msg, short g (short g (PK.of a t).encode ++ msg), sum⟩)) } := by rw [hp]; rfl
      have ak : asked g p = [.h (short g (PK.of a t).encode ++ msg), .h (PK.of a t).encode] := by rw [hp]; rfl
      rw [ev] at h
      clear ev
      rw [put_proc] at h
      split at h
      · rename_i e
        obtain ⟨rfl, rfl⟩ := e
        by_cases e : u = v
        · subst e
          simp only [update_self, Option.some.injEq] at h
          subst h
          exact .inr ⟨t, ht, ak ▸ List.mem_cons_of_mem _ List.mem_cons_self, ak ▸ List.mem_cons_self, Eq.refl (short g (short g (PK.of a t).encode ++ msg))⟩
        · exact .inl ((update_of_ne e ..).symm.trans h)
      · exact .inl h
    · rw [hp] at h; exact .inl h
  · rw [hp] at h; exact .inl h
def Backed (u : Once.Held G × Seen (Point.Ans (G := G))) : Prop := ∀ κ l v r, (u.1.2.proc κ l).req v = some r →
  From g u.1.1.1 (fun z => ⟨z, g z⟩ ∈ u.2) u.1.2 κ l r
theorem logged_grows {α : Type} (p : O G α) (l : Seen _) :
    ∀ r ∈ (fixed g (p.serve (logger watch) l)).support, l ⊆ r.2 := by
  induction p generalizing l with
  | ret a => intro r hr; rewrite [(PMF.mem_support_pure_iff _ _).1 hr]; exact List.Subset.refl _
  | draw q k ih => intro r hr; obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact ih b l r hb
  | ask z k ih =>
    intro r hr
    refine List.Subset.trans ?_ (ih (g z) _ r hr)
    split
    · exact List.subset_cons_self ..
    · exact List.Subset.refl _
theorem backed_step (x : Move G) (u : Once.Held G) (L) (h : Backed g (u, L)) :
    ∀ r ∈ (fixed g ((steps x u).serve (logger watch) L)).support, Backed g (r.1.2, r.2) := by
  intro r hr
  have grow := logged_grows g _ L r hr
  have still (e : Leaves (fun y => y.2 = u.2) (Once.step u.1 x u.2)) : Backed g (r.1.2, r.2) := by
    have : r.1.2 = u := Once.fixed_leaves g (leaves_serve (RangeKeys.leaves_bind (P' := fun y => y.2 = u) e fun y hy => by
      show (u.1, y.2) = u; rw [hy]) _ _) r hr
    rw [this]; exact fun κ l v c hc => (h κ l v c hc).mono g (fun _ => (grow ·)) (.refl _)
  cases x with
  | hash y => exact still fun _ => rfl
  | commit e op => exact still fun _ => rfl
  | sign i m =>
    refine still (leaves_via ?_ _)
    simp only [host]; split
    · exact RangeKeys.leaves_map _ fun _ => rfl
    · rfl
  | ask κ l y =>
    by_cases hl : l ∈ G.C
    · exact still (leaves_via (by simp only [host, if_pos hl]; rfl) _)
    have e : Once.step u.1 (.ask κ l y) u.2 = (act u.2 κ l u.1.1 y).via (real u.1.1.2) := by
      simp only [Once.step, host, if_neg hl, Common.via_via, Common.via_call]; rfl
    have nd := noDraw_via (noDraw_act u.2 κ l u.1.1 y) (noDraw_real u.1.1.2)
    rw [steps, e, fixed_eval g (noDraw_serve (r := logger watch) (noDraw_map _ nd) (fun _ _ _ => trivial) L),
      PMF.mem_support_pure_iff, eval_logger, eval_map, asked_map] at hr
    subst hr
    have le := (leaves_eval g (leaves_via (act_next u.1.1 u.2 κ l y) (real u.1.1.2))).le
    intro κ' l' v c hc
    rcases act_from g u.1.1 u.2 κ l y κ' l' v c _ rfl hc with h1 | h1
    · exact (h κ' l' v c h1).mono g (fun _ => List.mem_append_right _) le
    · exact h1.mono g (fun _ hz => List.mem_append_left _ (List.mem_map_of_mem (List.mem_filter.2 ⟨hz, rfl⟩))) le
theorem clash {u : Once.Held G} {L} (h : Backed g (u, L)) (t : Both u.1.1 u.2) : ¬ Hop.Apart mark L := by
  obtain ⟨κ, l, v, r, t, κ', l', v', r', t', h1, h2, e, ne⟩ := t
  obtain ⟨x, a1, a2, a3, a4⟩ := h κ l v r h1.1
  obtain ⟨x', b1, b2, b3, b4⟩ := h κ' l' v' r' h2.1
  obtain rfl : t = x := Option.some.inj (h1.2.symm.trans a1)
  obtain rfl : t' = x' := Option.some.inj (h2.2.symm.trans b1)
  intro apart
  have e1 := Point.h.inj (apart _ a3 _ b3 (a4.symm.trans (e.trans b4)))
  obtain ⟨e2, e3⟩ := List.append_inj e1 ((length_take64 _).trans (length_take64 _).symm)
  exact ne ⟨e3, Point.h.inj (apart _ a2 _ b2 e2)⟩
theorem logged_le (𝒜 : Adversary G) :
    ((twofold G).logged Move.isHash watch fun b _ _ => b).chance 𝒜 ≤
      ((twofold G).logged Move.isHash watch fun _ _ L => ¬ Hop.Apart mark L).chance 𝒜 := by
  have : ∀ z, Countable ((twofold G).V z) := fun z : Point G => inferInstanceAs (Countable z.Ans)
  refine on_le _ (fun g s t => s = t ∧ Backed g s) (fun g F F' h => avg_le_avg fun y hy => h _ _ _ ⟨rfl, ?_⟩)
    (fun g x s t F F' ⟨e, b⟩ h => e ▸ avg_le_avg fun y hy => h _ _ _ ⟨rfl, ?_⟩) (fun g f s t ⟨e, b⟩ => ?_) 𝒜
  · refine Once.fixed_leaves g (P := fun y => Backed g y.2)
      (RangeKeys.leaves_bind (leaves_serve (P := fun y => y.2.2 = State.empty) ?_ _ _) fun r hr κ l v c hc => ?_) y hy
    · show Leaves _ (raise (lower first)); rw [raise_lower]
      exact leaves_any _ fun _ => leaves_any _ fun _ => rfl
    · have hc : (r.1.2.2.proc κ l).req v = some c := hc
      rw [hr] at hc; exact absurd hc (by simp [State.empty])
  · have e' : raise ((twofold G).host x s.1) = steps x s.1 := raise_lower _
    rw [e'] at hy
    split at hy
    · rename_i o
      refine Once.fixed_leaves g (P := fun y => Backed g y.2) ?_ y hy
      cases x with
      | hash | commit => exact fun _ => b
      | ask | sign => simp [Move.isHash] at o
    · obtain ⟨r, hr, rfl⟩ := (PMF.mem_support_map_iff ..).1 ((Hop.fixed_map g _ _).symm ▸ hy :)
      exact backed_step g x s.1 s.2 b r hr
  · subst e
    show (PMF.pure (@decide (decide (Both s.1.1.1 s.1.2) = true) (propDecidable _)) : PMF Bool) true ≤
      PMF.pure (@decide (¬ Hop.Apart mark s.2) (propDecidable _)) true
    by_cases t : Both s.1.1.1 s.1.2
    · simp [t, clash g b t]
    · simp [t]

/-! ## Counts -/
theorem spread : Spread (twofold G) watch mark (1 / 2 ^ 512) := by
  intro z z' y' w _ _
  rw [← mean_ind, ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num)]
  match z, w with
  | .h x, _ =>
    show mean (unif Out) (fun o => ind (take 64 o = mark z' y')) ≤ _
    simpa using mean_take_set 64 (by norm_num) {mark z' y'} 1 (by simp)
theorem profile : (twofold G).Profile Move.isHash (fun _ => false) fun _ => 1 := Once.profile
def hashing : Need G → Bool | .hash _ => true | _ => false
theorem real_calls (A : Mat) (x : Need G) : (real A x).Calls watch (1 * (hashing x).toNat) := by
  have sh (κ l) (π : Plan G) (w) : (shares κ l π w).Calls watch 0 :=
    (Prog.Calls.each (a := 0) fun i => Prog.Calls.ite (Prog.Calls.pure _ _) (Prog.Calls.call_zero rfl 0).map).mono (by simp)
  cases x with
  | sealed e => exact ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
  | openings κ π w l => exact (sh ..).map
  | response κ π v l c => exact Prog.Calls.bind (sh ..) fun _ => Prog.Calls.bind (sh ..) fun _ => Prog.Calls.pure _ 0
  | _ => exact ⟨le_rfl, fun _ => trivial⟩
theorem act_calls (s : State G) (κ l a) (x : Ask G) : (act s κ l a x).Calls hashing 2 := by
  have many {β : Type} {n : ℕ} {f : Fin n → Step G β} (h : ∀ i, (f i).Calls hashing 0) : (each n f).Calls hashing 0 :=
    (Prog.Calls.each h).mono (by simp)
  have free {β γ : Type} {n : ℕ} {f : Fin n → Step G β} {k : (Fin n → β) → Step G γ} (h : ∀ i, (f i).Calls hashing 0)
      (h' : ∀ y, (k y).Calls hashing 2) : (each n f >>= k).Calls hashing 2 := Prog.Calls.bind_le (many h) h' le_rfl
  have pad (π : Plan G) (w ops) : (pads κ π w ops).Calls hashing 0 :=
    Prog.Calls.bind_le (b := 0) (many fun _ => ⟨le_rfl, fun _ => trivial⟩) (fun _ => Prog.Calls.pure _ 0) le_rfl
  have res (s : State G) (π v c n) : (respond s κ l π v c).Calls hashing n :=
    Prog.Calls.ite (Prog.Calls.call_zero rfl n).map trivial
  cases x with
  | deal =>
    exact Prog.Calls.ite trivial (free (n := G.Λ) (fun _ => ⟨le_rfl, fun _ => trivial⟩) fun _ =>
      free (n := G.Λ) (fun _ => ⟨le_rfl, fun _ => trivial⟩) fun _ => trivial)
  | take i => exact Prog.Calls.ite (free (n := G.Λ) (fun _ => ⟨le_rfl, fun _ => trivial⟩) fun _ => trivial) trivial
  | give | echoDeal | echoPlan => trivial
  | spares =>
    simp only [act]; split
    · refine Prog.Calls.ite (free (fun _ => many fun _ => ?_) fun _ => trivial) trivial
      exact Prog.Calls.ite (Prog.Calls.call_zero rfl 0) trivial
    · trivial
  | openKey | «open» =>
    simp only [act]; split
    · exact Prog.Calls.ite (Prog.Calls.call_zero rfl _).map trivial
    · trivial
  | vouch =>
    simp only [act]; split
    · exact Prog.Calls.ite (Prog.Calls.bind (pad ..) fun _ => Prog.Calls.pure _ 2) trivial
    · trivial
  | request =>
    simp only [act]; split
    · exact Prog.Calls.ite ⟨one_le_two, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩ trivial
    · trivial
  | answer v ops =>
    simp only [act]; split
    · refine Prog.Calls.ite ?_ trivial
      cases (s.proc κ l).known v with
      | some c => exact res ..
      | none =>
        refine Prog.Calls.bind (b := 2) (pad ..) (fun o => ?_)
        cases o with
        | none => trivial
        | some p => exact ⟨one_le_two, fun _ => ⟨le_rfl, fun _ => Prog.Calls.ite (res ..) trivial⟩⟩
    · trivial
theorem hashes {α : Type} {p : P α} {n : ℕ} (h : p.Calls (fun _ => true) n) : (p.via (hash (G := G))).Calls watch n :=
  (Prog.Calls.via (k := 1) (o' := watch) (g := hash (G := G)) (fun _ => ⟨le_rfl, fun _ => trivial⟩) h).mono (one_mul _).le
theorem own (hG : G.Fit E w) (𝒜 : Adversary G) {n : ℕ} (hA : Sends Move.isHash 𝒜 n) :
    (twofold G).Own Move.isHash (onSide watch) 𝒜 ((G.N * w + 2) * (n + 2)) := by
  have fin {β : Type} {p : O G β} (h : p.Calls watch (G.N * w + 2)) :
      Law.Spends (onSide watch) (lower p) (G.N * w + 2) fun _ _ => True := by
    refine spends_of (Prog.Calls.law ?_) (Hop.leaves_true _)
    exact (Prog.Calls.via (k := 1) (o' := onSide watch) (g := fun z => call (R := Common.Two Nothing Point.Ans) (Sum.inr z))
      (fun z => ⟨(one_mul _).ge, fun _ => trivial⟩) h).mono (one_mul _).le
  refine (owns _ _ _ _ _ _ _ _ (twofold G) _ _ 𝒜 n hA).1 (fun _ => True) _
    ⟨fun _ => fin ?_, fun x s o _ => fin ?_, fun f s _ => trivial⟩
  · exact Prog.Calls.sample_bind fun _ => Prog.Calls.bind (Prog.Calls.each fun _ => hashes hG.calls.1)
      fun _ => Prog.Calls.pure _ 2
  · refine Prog.Calls.map ?_
    cases x with
    | hash | commit => simp [Move.isHash] at o
    | ask κ l y =>
      simp only [Once.step, host]; split
      · trivial
      · simp only [Common.via_via, Common.via_call]
        exact (Prog.Calls.via (real_calls s.1.1.2) (act_calls s.2 κ l s.1.1 y)).mono (by omega)
    | sign i m =>
      simp only [Once.step, host]; split
      · rw [Common.via_map, Common.via_call]
        exact ((hashes (hG.calls.2.1 ..)).mono ((Nat.le_mul_of_pos_left w hG.size.1).trans (Nat.le_add_right ..))).map
      · trivial

theorem oneMessage : OneMessage := fun G E w hG 𝒜 n v hA hv => by
  obtain ⟨h1, h2⟩ := collides _ _ _ _ (twofold G) Move.isHash watch 𝒜
  refine (chance_two hG 𝒜).trans (h1.symm.trans_le ((logged_le 𝒜).trans ?_))
  exact ((h2 v 1 _ profile hv).1 Bytes mark _ (by positivity) spread).1 (own hG 𝒜 hA)
end RangeKeys.Digests
