import RangeKeys.Statement.ListsMessage
import RangeKeys.Proof.ListsSim
import RangeKeys.Proof.GuardsSpy
import RangeKeys.Proof.Counts
import Common.Hops.Main
/-! # Two messages under one digest need a collision of `H` -/
noncomputable section
namespace RangeKeys.Lists.Message
open Common Common.Hop ShortLived Classical Finset Function
open scoped ENNReal
variable {G : Setting} {Y : Pool G} {X : Full.Dealing G} {E : Fin G.f ↪ Party G} {w : ℕ} {α : Type}

abbrev Kept (Y : Pool G) := ((Rho × Mat) × Ring Y) × State Y
def first : Full.Code G X (((Rho × Mat) × (Fin Y.n → G.Γ.PK)) × Kept Y) := do
  let a ← sample (unif (Rho × Mat)); let k ← each Y.n fun _ => onH G.Γ.keygen
  pure ((a, fun i => (k i).1), (a, k), .empty)
def step (c : (Rho × Mat) × Ring Y) (x : Move Y X) (s : State Y) := served c.1 (fun i => (c.2 i).2) x s
def steps (x : Move Y X) (u : Kept Y) : Full.Code G X (x.Reply × Kept Y) := (fun r => (r.1, u.1, r.2)) <$> step u.1 x u.2
def Doubt (a : Rho × Mat) (s : State Y) : Prop := s.Mixed a ∨ s.Few a
def mixing (Y : Pool G) (X : Full.Dealing G) : Game ((Rho × Mat) × (Fin Y.n → G.Γ.PK)) (Move.Reply (Y := Y) (X := X)) (Forgery Y) :=
  Game.on Full.Point.law first steps fun _ u => pure (decide (Doubt u.1.1 u.2))
def watch : Full.Point G X → Bool | .h _ => true | _ => false
def mark : (z : Full.Point G X) → z.Ans → Bytes | .h _, o => take 64 o | _, _ => []
theorem mixed_eq (𝒜 : Adversary Y X) : mixed 𝒜 = (mixing Y X).chance 𝒜 := by
  have e : Hop.play first steps (fun _ u => pure (decide (Doubt u.1.1 u.2))) 𝒜 = (fun p : Prop => decide p) <$> (do
      let a ← sample (unif (Rho × Mat)); let k ← each Y.n fun _ => onH G.Γ.keygen
      let y ← ((𝒜 (a, fun j => (k j).1)).serve (host a) .empty).via (below fun j => (k j).2)
      pure (Doubt a y.2) : Full.Code G X Prop) := by
    simp only [Hop.play, first, LawfulMonad.bind_assoc, pure_bind, _root_.map_bind, map_pure]
    refine congrArg _ (funext fun a => congrArg _ (funext fun k => ?_))
    rw [show steps = fun x (u : Kept Y) => (fun r => (r.1, u.1, r.2)) <$> step u.1 x u.2 from rfl, Reshare.serve_const step,
      bind_map_left, Common.via_serve]
    rfl
  rw [mixed, mixing, chance_on, e, lazy_map, ← Full.map_decide, show (fun p : Prop => p) = id from rfl, PMF.map_id]
  rfl
abbrev Seen' (G : Setting) (X : Full.Dealing G) := Seen (Full.Point.Ans (G := G) (X := X))
/-- The log holds the two calls behind each digest. -/
def Backed (u : Kept Y) (log : Seen' G X) : Prop := Sure u.1.1 u.2 ∧ ∀ (L : Listing Y) κ l v r t,
  ((u.2.steps L).1.proc κ l).req v = some r → ((u.2.steps L).1.proc κ l).t = some t → ∃ o o' : Out,
    ⟨.h (PK.of u.1.1 t).encode, o⟩ ∈ log ∧ ⟨.h (take 64 o ++ r.msg), o'⟩ ∈ log ∧ r.mu = take 64 o'
theorem grows (p : Full.Code G X α) (log : Seen' G X) : Leaves (fun r => log ⊆ r.2) (p.serve (logger watch) log) :=
  leaves_serve_inv (I := (log ⊆ ·)) (fun z l h y => by
    show log ⊆ ite ..; split; exacts [List.Subset.trans h (List.subset_cons_self ..), h]) p (List.Subset.refl _)
theorem backed_step (x : Move Y X) (u : Kept Y) (log) (h : Backed u log) :
    Leaves (fun r => Backed r.1.2 r.2) ((steps x u).serve (logger watch) log) := by
  have sure := leaves_serve (leaves_via (host_sure u.1.1 x h.1) (below fun i => (u.1.2 i).2)) (logger watch) log
  suffices z : Leaves (fun r => ∀ (L : Listing Y) κ l v q, ((r.1.2.steps L).1.proc κ l).req v = some q →
      ((u.2.steps L).1.proc κ l).req v = some q ∨ ∀ t, ((r.1.2.steps L).1.proc κ l).t = some t → ∃ o o' : Out,
        ⟨.h (PK.of u.1.1 t).encode, o⟩ ∈ r.2 ∧ ⟨.h (take 64 o ++ q.msg), o'⟩ ∈ r.2 ∧ q.mu = take 64 o')
      ((step u.1 x u.2).serve (logger watch) log) by
    rw [steps, serve_map]
    refine RangeKeys.leaves_bind (leaves_and (leaves_and z sure) (grows _ log)) fun r ⟨⟨h1, h2⟩, h3⟩ =>
      ⟨h2.1, fun L κ l v q t e1 e2 => (h1 L κ l v q e1).elim (fun e => ?_) (· t e2)⟩
    obtain ⟨t', ht⟩ := Option.ne_none_iff_exists'.1 (((h.1 L).proc κ l).req v (by simp [e])).1
    obtain rfl : t' = t := Option.some.inj ((((h2.2 L).proc κ l).t _ ht).symm.trans e2)
    obtain ⟨o, o', b1, b2, b3⟩ := h.2 L κ l v q t' e ht
    exact ⟨o, o', h3 b1, h3 b2, b3⟩
  have still (e : Leaves (fun y => ∀ L κ l, ((y.2.steps L).1.proc κ l).req = ((u.2.steps L).1.proc κ l).req) (step u.1 x u.2)) :
      Leaves (fun r => ∀ (L : Listing Y) κ l v q, ((r.1.2.steps L).1.proc κ l).req v = some q →
      ((u.2.steps L).1.proc κ l).req v = some q ∨ ∀ t, ((r.1.2.steps L).1.proc κ l).t = some t → ∃ o o' : Out,
        ⟨.h (PK.of u.1.1 t).encode, o⟩ ∈ r.2 ∧ ⟨.h (take 64 o ++ q.msg), o'⟩ ∈ r.2 ∧ q.mu = take 64 o')
      ((step u.1 x u.2).serve (logger watch) log) :=
    leaves_mono (leaves_serve e (logger watch) log) fun r hr L κ l v q z => Or.inl (by rwa [hr L κ l] at z)
  cases x with
  | turn L κ t =>
    by_cases o : u.2.opened κ = some L
    swap; · exact still (by simp only [step, served, host, if_neg o]; exact fun _ _ _ => rfl)
    have e : step u.1 (.turn L κ t) u.2 = (fun y => (some y.1, u.2.after L κ t y.2)) <$>
        (Full.host u.1.1 (fun _ => ()) (t.move κ) (u.2.steps L)).via (common L) := by
      simp only [step, served, host, if_pos o, Common.via_map, up_below]
    have lift {P : Full.State L.on → Prop} (z : ∀ y, P y → ∀ k l, (y.1.proc k l).req = ((u.2.steps L).1.proc k l).req)
        (p : Leaves (fun y => P y.2) (Full.host u.1.1 (fun _ => ()) (t.move κ) (u.2.steps L))) := still (by
      rw [e]; refine RangeKeys.leaves_bind (leaves_via p _) fun y hy L' k l => ?_
      by_cases c : L' = L
      · subst c; simpa [State.after] using z _ hy k l
      · simp [State.after, update_of_ne c])
    by_cases q : ∃ l v m s, t = .ask l (.request v m s)
    · obtain ⟨l, v, m, s, rfl⟩ := q
      by_cases g : l ∉ L.bad ∧ ∃ π t, ((u.2.steps L).1.proc κ l).plan = some π ∧ ((u.2.steps L).1.proc κ l).t = some t ∧
          v < π.size ∧ ((u.2.steps L).1.proc κ l).req v = none
      · obtain ⟨hl, π, t, g1, g2, g3⟩ := g
        rw [e, host_ask, if_neg hl]
        simp only [act, g1, g2, g3, and_self, if_true]
        intro p p' L' k j i r z
        by_cases c : L' = L
        · subst c
          simp only [State.after, update_self, put_proc] at z ⊢
          split at z
          · rename_i b; rw [if_pos b]
            by_cases d : i = v
            · subst d; simp only [update_self, Option.some.injEq] at z; subst z
              exact .inr fun t' et => ⟨p, p', by cases et; exact .tail _ (.head _), .head _, rfl⟩
            · exact .inl (by rw [b.1, b.2]; simpa only [update_of_ne d] using z)
          · exact .inl z
        · exact .inl (by simpa [State.after, update_of_ne c] using z)
      · refine lift (P := (· = u.2.steps L)) (fun y e _ _ => e ▸ rfl) ?_
        rw [host_ask]; split
        · rfl
        · rename_i hl
          simp only [act]; split
          · rename_i g1 g2; rw [if_neg fun z => g ⟨hl, _, _, g1, g2, z⟩]; rfl
          · rfl
    · refine lift (P := fun y => Off (G := L.on) κ (u.2.steps L) y ∧ ∀ l, (y.1.proc κ l).req = ((u.2.steps L).1.proc κ l).req)
        (fun y z k l => ?_) (leaves_and (turn_off _ _ t _) ?_)
      · by_cases c : k = κ; exacts [c ▸ z.2 l, by rw [(z.1 k c).1]]
      · cases t with
        | ask l x =>
          rw [host_ask]; split
          · exact fun _ => rfl
          · exact RangeKeys.leaves_bind (leaves_via (leaves_via (act_req (G := L.on) _ _ κ l x fun v m s e => q ⟨l, v, m, s, e ▸ rfl⟩) _) _) fun _ => id
        | points i => simp only [Full.host]; split; exacts [leaves_any _ fun _ => leaves_any _ fun _ _ => rfl, fun _ => rfl]
        | seeds l => simp only [Full.host]; split; · split; exacts [RangeKeys.leaves_map _ fun _ _ => rfl, fun _ => rfl]
                     · exact fun _ => rfl
        | scores i φ =>
          simp only [Full.host]; split; exacts [leaves_any _ fun _ => leaves_any _ fun _ => leaves_any _ fun _ _ => rfl, fun _ => rfl]
  | «open» κ L => exact still (by show ∀ L' k l, (((u.2.begin κ L).steps L').1.proc k l).req = _; unfold State.begin; split <;> exact fun _ _ _ => rfl)
  | hash | commit | draw => exact still (leaves_via (RangeKeys.leaves_map _ fun _ _ _ _ => rfl) _)
  | sign => exact still (leaves_via (by simp only [host]; split; exacts [RangeKeys.leaves_map _ fun _ _ _ _ => rfl, fun _ _ _ => rfl]) _)
theorem clash {u : Kept Y} {log : Seen' G X} (h : Backed u log) (t : u.2.Mixed u.1.1) : ¬ Hop.Apart mark log := fun apart => by
  obtain ⟨L, κ, v, l, l', r, h1, r', h2, t, h3, t', h4, e, ne⟩ := t
  obtain ⟨o, p, a1, a2, a3⟩ := h.2 L κ l v r t h1 h3
  obtain ⟨o', p', b1, b2, b3⟩ := h.2 L κ l' v r' t' h2 h4
  have x := Full.Point.h.inj (apart _ a2 _ b2 (a3.symm.trans (e.trans b3)))
  obtain ⟨y, z⟩ := List.append_inj x (by rw [length_take64, length_take64])
  exact ne ⟨Full.Point.h.inj (apart _ a1 _ b1 y), z⟩
theorem mixed_of_few {a} {s : State Y} (h : Sure a s) (f : s.Few a) : s.Mixed a := by
  obtain ⟨L, κ, l, v, π, r, hL, held, few⟩ := f
  obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.1 (((h L).proc κ l).req v (by simp [held.2.1])).1
  by_contra n
  refine few ⟨t, ht, ?_⟩
  have key (A : Finset (Party G)) (q : G.N - G.f ≤ #A + #L.bad) : G.N - 2 * G.f ≤ #A := by have := hL.1; omega
  refine (key _ held.2.2).trans (card_le_card fun j hj => ?_)
  simp only [mem_filter, mem_univ, true_and] at hj ⊢
  obtain ⟨hj, -, r', hr, e1, -⟩ := hj
  obtain ⟨t', ht'⟩ := Option.ne_none_iff_exists'.1 (((h L).proc κ j).req v (by simp [Option.mem_def.1 hr])).1
  exact ⟨hj, r', t', ⟨hr, ht'⟩, not_not.1 fun c =>
    n ⟨L, κ, v, j, l, r', hr, r, held.2.1, t', ht', t, ht, e1, fun z => c ⟨z.2, z.1⟩⟩⟩
theorem logged_le (𝒜 : Adversary Y X) : ((mixing Y X).logged Move.isHash watch fun b _ _ => b).chance 𝒜 ≤
    ((mixing Y X).logged Move.isHash watch fun _ _ L => ¬ Hop.Apart mark L).chance 𝒜 := by
  have : ∀ z, Countable ((mixing Y X).V z) := fun z : Full.Point G X => inferInstanceAs (Countable z.Ans)
  refine on_le _ (fun _ s t => s = t ∧ Backed s.1 s.2) (fun g F F' h => avg_le_avg fun y hy => h _ _ _ ⟨rfl, ?_⟩)
    (fun g x s t F F' ⟨e, b⟩ h => e ▸ avg_le_avg fun y hy => h _ _ _ ⟨rfl, ?_⟩) (fun g f s t ⟨e, b⟩ => ?_) 𝒜
  · refine fixed_leaves g (P := fun y => Backed y.2.1 y.2.2) (RangeKeys.leaves_bind (leaves_serve (P := fun y => y.2.2 = State.empty) ?_ _ _)
      fun r hr => ?_) y hy
    · show Leaves _ (raise (lower first)); rw [raise_lower]
      exact leaves_any _ fun _ => leaves_any _ fun _ => rfl
    · show Backed r.1.2 r.2
      unfold Backed; rw [hr]; exact ⟨sure_empty _, fun _ _ _ _ _ _ e => by cases e⟩
  · have e' : raise ((mixing Y X).host x s.1) = steps x s.1 := raise_lower _
    rw [e'] at hy
    refine fixed_leaves g (P := fun y => Backed y.2.1 y.2.2) ?_ y hy
    split
    · rename_i o
      have k : Leaves (fun r => r.2 = s.1.2) (step s.1.1 x s.1.2) := by
        cases x with
        | hash | commit | draw => refine leaves_via ?_ _; simp only [host]; exact RangeKeys.leaves_map _ fun _ => rfl
        | _ => cases o
      exact RangeKeys.leaves_bind (P := fun r => r.2 = s.1) (RangeKeys.leaves_bind k fun r e => by
        show (s.1.1, r.2) = s.1; rw [e]; rfl) fun r hr => by show Backed r.2 s.2; rw [hr]; exact b
    · exact RangeKeys.leaves_bind (backed_step x s.1 s.2 b) fun _ => id
  · subst e
    show (PMF.pure (@decide (decide (Doubt s.1.1.1 s.1.2) = true) (propDecidable _)) : PMF Bool) true ≤
      PMF.pure (@decide (¬ Hop.Apart mark s.2) (propDecidable _)) true
    by_cases t : Doubt s.1.1.1 s.1.2
    · simp [t, clash b (t.elim id (mixed_of_few b.1))]
    · simp [t]
theorem spread : Spread (mixing Y X) watch mark (1 / 2 ^ 512) := by
  intro z z' y' w _ _
  rw [← mean_ind, Guard.ofReal_half]
  match z, w with
  | .h x, _ =>
    show mean (unif Out) (fun o => ind (take 64 o = mark z' y')) ≤ _
    simpa using mean_take_set 64 (by norm_num) {mark z' y'} 1 (by simp)
theorem profile : (mixing Y X).Profile Move.isHash (fun _ => false) fun _ => 1 := by
  intro x s h
  cases x with
  | hash y => exact ⟨lower (Full.read (.h y)), rfl, fun _ => weigh_side _ le_rfl⟩
  | commit e op => exact ⟨lower (Full.read (.g e op)), rfl, fun _ => weigh_side _ le_rfl⟩
  | draw e σ => exact ⟨lower (Full.read (.draw e σ)), rfl, fun _ => weigh_side _ le_rfl⟩
  | _ => cases h
section
variable {G : Setting} {X : Full.Dealing G}
def hashy : Need G → Bool | .hash _ => true | _ => false
theorem act_calls (s : RangeKeys.State G) (κ l a) (x : Ask G) : (act s κ l a x).Calls hashy 2 := by
  have z {y : Need G} (h : hashy y = false) : (call y : Step G _).Calls hashy 0 := .call_zero h 0
  have pad (π : Plan G) (w ops) : (pads κ π w ops).Calls hashy 0 := by
    unfold pads; exact .bind_le (Count.quiet_each fun _ => z rfl) (fun _ => .pure _ 0) le_rfl
  have res (s : RangeKeys.State G) (π v c) : (respond s κ l π v c).Calls hashy 0 := .ite (z rfl).map trivial
  cases x with
  | deal => exact .ite trivial (.bind_le (Count.quiet_each fun _ => z rfl) (fun _ => .bind (Count.quiet_each fun _ => z rfl) fun _ => .pure _ 0) (by omega))
  | take i => exact .ite (.bind_le (Count.quiet_each fun _ => z rfl) (fun _ => .pure _ 0) (by omega)) trivial
  | give | echoDeal | echoPlan => trivial
  | spares =>
    simp only [act]; split
    · exact .ite (.bind_le (Count.quiet_each fun _ => Count.quiet_each fun _ => .ite (z rfl) trivial) (fun _ => .pure _ 0) (by omega)) trivial
    · trivial
  | openKey | «open» => simp only [act]; split; exacts [.ite ((z rfl).mono (by omega)).map trivial, trivial]
  | vouch => simp only [act]; split; exacts [.ite (.bind_le (pad ..) (fun _ => .pure _ 0) (by omega)) trivial, trivial]
  | request => simp only [act]; split; exacts [.ite ⟨one_le_two, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩ trivial, trivial]
  | answer v ops =>
    simp only [act]; split
    · refine .ite ?_ trivial
      cases (s.proc κ l).known v with
      | some c => exact (res ..).mono (by omega)
      | none =>
        refine .bind_le (b := 2) (pad ..) (fun o => ?_) le_rfl
        cases o with
        | none => trivial
        | some p => exact ⟨one_le_two, fun _ => ⟨le_rfl, fun _ => .ite (res ..) trivial⟩⟩
    · trivial
theorem turn_calls (a sk κ) (t : Turn G X) (s) : (Full.host a sk (t.move κ) s).Calls watch 2 := by
  have z {y : Full.Point G X} (h : watch y = false) : (Full.read y).Calls watch 0 := .call_zero h 0
  have co (e) : (Full.route (X := X) (.coins e)).Calls watch 0 := .bind (z rfl) fun _ => .bind (z rfl) fun _ => .bind (z rfl) fun _ => .pure _ 0
  cases t with
  | ask l x =>
    rw [host_ask]; refine .ite trivial (.map ?_)
    rw [Common.via_via]
    refine (Prog.Calls.via (k := 1) (fun y => ?_) (act_calls ..)).mono (by omega)
    have sh (κ l π u) : ((shares κ l π u).via (Full.route (G := G) (X := X))).Calls watch 0 := by
      rw [shares, via_each]; exact Count.quiet_each fun _ => by rw [via_ite]; exact .ite trivial (by rw [Common.via_map]; exact .map (by rw [coins, via_call]; exact co _))
    cases y with
    | hash x => exact .call_one _
    | commit | test => exact ⟨le_rfl, fun _ => trivial⟩
    | sealed => exact ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩⟩
    | points | spare => exact ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩
    | openings => rw [real, Common.via_map]; exact .map (sh ..)
    | response => simp only [real, Common.via_bind]; exact .bind (sh ..) fun _ => .bind (sh ..) fun _ => .pure _ 0
  | points i => exact .ite (.bind_le (Count.quiet_each fun _ => z rfl) (fun _ => .bind (z rfl) fun _ => .pure _ 0) (by omega)) trivial
  | seeds l =>
    simp only [Full.host]; split
    · exact .ite (.map ((Count.quiet_each fun _ => Count.quiet_each fun _ => .ite (.map (z rfl)) (.pure _ 0)).mono (by omega))) trivial
    · trivial
  | scores i φ => exact .ite (.bind_le (Count.quiet_each fun _ => z rfl) (fun _ => .bind (Count.quiet_each fun _ => co _) fun _ =>
      .bind (z rfl) fun _ => .pure _ 0) (by omega)) trivial
end
theorem own (hY : Y.Fit E w) (𝒜 : Adversary Y X) {n : ℕ} (hA : Sends Move.isHash 𝒜 n) :
    (mixing Y X).Own Move.isHash (onSide watch) 𝒜 ((2 + (Y.n + 1) * w) * (n + 2)) := by
  have fin {β : Type} {p : Full.Code G X β} (h : p.Calls watch (2 + (Y.n + 1) * w)) :
      Law.Spends (onSide watch) (lower p) (2 + (Y.n + 1) * w) fun _ _ => True := by
    refine spends_of (Prog.Calls.law ?_) (Hop.leaves_true _)
    exact (Prog.Calls.via (k := 1) (o' := onSide watch) (g := fun z => call (R := Two Nothing Full.Point.Ans) (Sum.inr z))
      (fun z => ⟨(one_mul _).ge, fun _ => trivial⟩) h).mono (one_mul _).le
  have oh {β : Type} {p : P β} (h : p.Calls (fun _ => true) w) : (onH (X := X) p).Calls watch w :=
    (Prog.Calls.via (k := 1) (fun _ => .call_one _) h).mono (one_mul _).le
  refine (owns _ _ _ _ _ _ _ _ (mixing Y X) _ _ 𝒜 n hA).1 (fun _ => True) _ ⟨fun _ => fin ?_, fun x s o _ => fin ?_, fun f s _ => trivial⟩
  · exact .sample_bind fun _ => .bind_le (.each fun _ => oh hY.base.calls.1) (fun _ => .pure _ 0) (by nlinarith)
  · refine .map ?_
    cases x with
    | hash | commit | draw => simp [Move.isHash] at o
    | «open» => trivial
    | turn L κ t =>
      simp only [step, served, host, via_ite, Common.via_map, up_below]
      refine .ite (.map ((Prog.Calls.via (k := 1) (o := watch) (fun z => ?_) (turn_calls ..)).mono (by omega))) trivial
      cases z <;> exact (Prog.Calls.call _).mono (one_mul _).ge
    | sign i m =>
      simp only [step, served, host, via_ite, Common.via_map, via_call]
      exact .ite (.map ((oh (hY.base.calls.2.1 ..)).mono (by nlinarith))) trivial
theorem oneMessage : OneMessage := fun G Y X E w hY => ⟨fun 𝒜 n v hA hv => by
    obtain ⟨h1, h2⟩ := collides _ _ _ _ (mixing Y X) Move.isHash watch 𝒜
    refine (mixed_eq 𝒜).trans_le (h1.symm.trans_le ((logged_le 𝒜).trans ?_))
    exact ((h2 v 1 _ profile hv).1 Bytes mark _ (by positivity) spread).1 (own hY 𝒜 hA),
  fun s a f hL no x hx l π r t h1 h2 => by
    obtain ⟨-, j, π', r', t', h3, h4, h5, h6⟩ := mem_filter.1 (mem_filter.1 hx).1
    have fit : ∀ {p p' : Party G → Prop}, Quorum (G := f.L.on) p → Quorum (G := f.L.on) p' → ∃ i, p i ∧ p' i := fun {p p'} q q' =>
      let ⟨i, _, z⟩ := (fit_bare hY).meet (quorum_moves hY hL (p' := fun j => p (f.L.perm.symm j)) (fun _ _ y => by simpa using y) q)
        (quorum_moves hY hL (p' := fun j => p' (f.L.perm.symm j)) (fun _ _ y => by simpa using y) q')
      ⟨_, z⟩
    obtain ⟨i, ⟨-, u, u1, u2, -⟩, -, u', u3, u4, -⟩ := fit h1.2.2 h3.2.2
    obtain rfl : u = u' := Option.some.inj ((Option.mem_def.1 u1).symm.trans u3)
    by_contra c
    exact no ⟨f.L, x.1, x.2, l, j, r, h1.2.1, r', h3.2.1, t, h2, t', h5, u2.symm.trans u4, fun z => c ⟨z.2.trans h4, z.1.trans h6⟩⟩⟩
end RangeKeys.Lists.Message
