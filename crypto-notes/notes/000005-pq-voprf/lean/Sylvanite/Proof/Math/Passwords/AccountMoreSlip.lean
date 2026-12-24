import Sylvanite.Proof.Math.Passwords.AccountDefs
import Sylvanite.Proof.Math.Passwords.WebSlip
/-! `slip` is rarely won: `more` is `binding` behind a layer, and two stored records, each with a random nonce,
are rarely equal. -/
open ENNReal
namespace Sylvanite.Pw.Account
open Final Final.Model Harden Privacy Web
open Sylvanite.Comp hiding pure
variable {K St SK α σ Leak : Type} (shape : Bytes → Option Shape) (b : Bool)

private local instance : Raid.Channel := .closed

/-! ### Binding -/

/-- The references after a call. -/
def refs : ∀ q : Blind, q.Ans → List Bytes → List Bytes
  | .load _ k, ok, l => if ok then l ++ [k] else l
  | _, _, l => l

def script : ∀ q : More, Rear Unit Unit × List Bytes → Comp Rogue Rogue.Ans (q.Ans × Rear Unit Unit × List Bytes)
  | .draw, s => pure ((), s)
  | .call (.rekey ..), s => pure (.error .malformed, s)
  | .call (.finish j resp), s =>
    (fun o => (if j ∈ s.1.hushed ∧ o.1 = .error .denied then .ok () else o.1, { s.1 with
      back := o.2
      got := if j ∉ s.1.hushed ∧ s.1.back.opened.length < o.2.opened.length then (j, s.1.back.opened.length) :: s.1.got
        else s.1.got }, s.2)) <$>
      plan b (.finish j resp) s.1.back
  | .call q, s => (fun o => (o.1, { s.1 with back := o.2 }, refs q o.1 s.2)) <$> plan b q s.1.back
  | .stray c i a pw, s => s.1.back.stored[i]?.elim (pure (.error .malformed, s)) fun x =>
    (fun o => (o.1, { s.1 with back := o.2 }, s.2)) <$>
      opening s.1.back (.verify · (Back.pick b a) (Back.pick b pw) (some (strayed s.2 c x.1))) c (a, pw) false
  | .quiet c i pw, s => s.1.back.stored[i]?.elim (pure (.error .malformed, s)) fun x =>
    (fun o => (o.1, { s.1 with back := o.2, hushed := s.1.back.jobs.length :: s.1.hushed }, s.2)) <$>
      opening s.1.back (.verify · (Back.pick b x.2.1) (Back.pick b pw) (some x.1)) c (x.2.1, pw) false
  | .move c j, s => (s.1.got.lookup j).elim (pure (.error .malformed, s)) fun i =>
    (fun o => (o.1, { s.1 with back := o.2 }, s.2)) <$> plan b (.rekey c i) s.1.back

noncomputable def books : Front Rogue Rogue.Ans More More.Ans where
  ω := Rear Unit Unit × List Bytes
  init := ({}, [])
  step q s := (if s.1.drawn then pure s.1 else (fun d => { s.1 with back.decoy := d, drawn := true }) <$> Comp.coin (bytes 32)) >>=
    fun r => script b q (r, s.2)

theorem books_light : (books b).Light Rogue.weights More.weights := by
  have p (q s) : (script b q s).Cost (fun _ => 1) 1 := by
    rcases q with _ | (_ | _ | _ | _ | _) | ⟨_, i, _⟩ | ⟨_, i, _⟩ | ⟨_, i⟩ <;> simp only [script]
    any_goals exact (plan_cost ..).map _
    any_goals exact .pure ..
    on_goal 3 => cases s.1.got.lookup i; exacts [.pure .., (plan_cost ..).map _]
    all_goals cases s.1.back.stored[i]?; exacts [.pure .., ((Cost.ask _).map _).map _]
  have c (q s) : ((books b).step q s).Cost (fun _ => 1) 1 := by
    simp only [books]
    split
    · exact p _ _
    · exact .sample _ _ _ fun _ => p _ _
  exact ⟨rfl, rfl, rfl, rfl, rfl, fun q s => ⟨Cost.zero _, Cost.zero _, c q s, c q s⟩⟩

def glue (r : Rear Unit Unit) (x : Shop K St) : Rear K St := ⟨join r.back x, r.drawn, r.hushed, r.got⟩

theorem keys_kept (q : Rogue) (h : ∀ p k, q ≠ .load p k) (x : Shop K St) :
    (Shop.step (SK := SK) shape q x).All (·.2.keys = x.keys) := by
  cases q <;> simp only [Shop.step, Shop.begin]
  case load => exact (h _ _ rfl).elim
  case finish =>
    split
    · exact .pure _ rfl
    · exact .map (.of_forall _ fun _ => rfl)
    · exact .map (.of_forall _ fun r => by cases r <;> rfl)
  all_goals exact .map (.of_forall _ fun _ => rfl)

theorem act_sim (q) (r) (x : Shop K St) : (Rear.act shape b q (glue r x) : Hon K St SK _) =
    (fun o => (o.1.1, glue o.1.2.1 o.2)) <$> (script b q (r, x.keys.map (·.1))).sim (Shop.step shape) x := by
  rcases q with _ | (_ | _ | _ | _ | _) | ⟨c, i, a, pw⟩ | ⟨c, i, pw⟩ | ⟨c, i⟩ <;> simp only [Rear.act, script, glue]
  any_goals rfl
  any_goals (rw [plan_sim]; simp only [sim_map, Functor.map_map]; rfl)
  on_goal 3 =>
    cases r.got.lookup i
    · rfl
    · simp only [Option.elim]; rw [plan_sim]; simp only [sim_map, Functor.map_map]; rfl
  all_goals
    rw [show (join r.back x).stored = r.back.stored from rfl]
    cases r.back.stored[i]?
    · rfl
    · simp only [Option.elim, Back.begin, opening, sim_map, sim_ask, Functor.map_map]; rfl

theorem script_keeps (q) (r) (x : Shop K St) : ((script b q (r, x.keys.map (·.1))).sim (Shop.step (SK := SK) shape) x).All
    fun o => o.1.2.2 = o.2.keys.map (·.1) := by
  have ask {β} (q : Rogue) (h : ∀ p k, q ≠ .load p k) (f : q.Ans → β) :
      ((f <$> Comp.ask (R := Rogue.Ans) q).sim (Shop.step (SK := SK) shape) x).All fun o => o.2.keys = x.keys := by
    rw [sim_map, sim_ask]; exact .map (keys_kept shape q h x)
  have pl (q : Blind) (h : ∀ p k, q ≠ .load p k) (s) :
      ((plan b q s).sim (Shop.step (SK := SK) shape) x).All fun o => o.2.keys = x.keys := by
    rcases q with _ | _ | ⟨c, i | a, pw⟩ | ⟨c, i⟩ | ⟨j, r⟩ <;> simp only [plan, opening]
    · exact (h _ _ rfl).elim
    · split; exacts [.pure _ rfl, ask _ (by simp) _]
    · split
      · split; exacts [.pure _ rfl, ask _ (by simp) _]
      · exact .pure _ rfl
    · split; exacts [.pure _ rfl, ask _ (by simp) _]
    · cases s.opened[i]?; exacts [.pure _ rfl, ask _ (by simp) _]
    · exact ask _ (by simp) _
  rcases q with _ | (_ | _ | _ | _ | _) | ⟨c, i, a, pw⟩ | ⟨c, i, pw⟩ | ⟨c, i⟩ <;> simp only [script]
  · exact .pure _ rfl
  · simp only [plan, sim_map, sim_ask, Shop.step, Functor.map_map]
    exact .map (.of_forall _ fun k => by cases k <;> simp [refs])
  · rw [sim_map]; exact .map ((pl _ (by simp) _).mono fun _ e => by rw [e]; rfl)
  · rw [sim_map]; exact .map ((pl _ (by simp) _).mono fun _ e => by rw [e]; rfl)
  · exact .pure _ rfl
  · rw [sim_map]; exact .map ((pl _ (by simp) _).mono fun _ e => by rw [e])
  on_goal 3 =>
    cases r.got.lookup i
    · exact .pure _ rfl
    · simp only [Option.elim]; rw [sim_map]; exact .map ((pl _ (by simp) _).mono fun _ e => by rw [e])
  all_goals
    cases r.back.stored[i]?
    · exact .pure _ rfl
    · simp only [Option.elim, opening, Functor.map_map]
      rw [sim_map, sim_ask]
      exact .map ((keys_kept shape _ (by simp) x).mono fun _ e => by rw [e])

/-- `more` with the verdict of `binding`. -/
def bound : Game More More.Ans Unit :=
  { more shape b with judge := fun _ s => (binding shape).judge (SK := Unit) () s.back.shop }

variable (S : Scheme Bytes H Leak) (hard : Stretch → Bytes → Bytes → Bytes) {M : Model Bytes H}

/-- The layer with the references read from the shop. -/
noncomputable def reading : Game More More.Ans Unit where
  σ K St _ := Rear Unit Unit × Shop K St
  init := pure ({}, {})
  step q s := (fun o => (o.1.1, o.1.2.1, o.2)) <$> ((books b).step q (s.1, s.2.keys.map (·.1))).sim (Shop.step shape) s.2
  tick _ s := s
  judge _ s := (binding shape).judge (SK := Unit) () s.2

theorem map_congr_support {β γ} (p : PMF β) {f g : β → γ} (h : ∀ a ∈ p.support, f a = g a) : p.map f = p.map g :=
  bind_congr_support p fun a e => by simp only [Function.comp, h a e]

theorem bound_eq (A : Adv M Leak More More.Ans Unit) :
    (bound shape b).play S hard A = (binding shape).play S hard ((books b).adv A) := by
  rw [← play_through]
  refine (Game.play_along S hard (g := bound shape b) (g' := reading shape b) (fun s => glue s.1 s.2) (s₀ := ({}, {})) rfl rfl ?_
    (fun _ _ => rfl) (fun _ _ => rfl) A).trans (Game.play_along S hard (g := (binding shape).through (books b)) (g' := reading shape b)
      (fun s => ((s.1, s.2.keys.map (·.1)), s.2)) (s₀ := ({}, {})) rfl rfl ?_ (fun _ _ => rfl) (fun _ _ => rfl) A).symm
  · rintro τ h hr q ⟨⟨bk, _ | _, hu, go⟩, x⟩ t <;> simp only [reading, books, bound, more, Rear.draw, glue]
    · simp only [Bool.false_eq_true, if_false, bind_map_left, sim_bind, sim_coin, map_bind, run_bind, run_ask, run_coin, hr,
        PMF.bind_map, PMF.map_bind, Function.comp_def]
      refine congrArg _ (funext fun d => ?_)
      erw [act_sim shape b q ⟨{ bk with decoy := d }, true, hu, go⟩ x]
      simp only [Comp.run_map, PMF.map_comp]; rfl
    · simp only [if_true, pure_bind]
      erw [act_sim shape b q ⟨bk, true, hu, go⟩ x]
      simp only [Comp.run_map, PMF.map_comp]; rfl
  · rintro τ h hr q ⟨r, x⟩ t
    have k : (((books b).step q (r, x.keys.map (·.1))).sim (Shop.step (SK := S.SK) shape) x).All
        fun o => o.1.2.2 = o.2.keys.map (·.1) := by
      simp only [books]
      split
      · exact script_keeps ..
      · exact .sample _ _ fun _ _ => script_keeps ..
    simp only [reading, Game.through, Comp.run_map, PMF.map_comp]
    refine map_congr_support _ fun o e => ?_
    have := k.run h t o e
    obtain ⟨⟨⟨a, r, l⟩, y⟩, t⟩ := o
    dsimp only at this; subst this; rfl

/-! ### Repeated records -/

section
variable {h : ∀ q : Call K St SK, σ → PMF (q.Ans × σ)} (hr : ∀ n t, h (.rand n) t = (bytes n).map (·, t))

theorem act_keeps (q) {s : Rear K St} (e : Booked s.back) : Sp {} (fun o => Booked o.2.back ∧
    o.2.back.stored.length ≤ s.back.stored.length + 1 ∧ ((∀ j r, q ≠ .call (.finish j r)) → o.2.back.stored = s.back.stored))
    (Rear.act shape b q s : Hon K St SK _) 0 := by
  have z := Nat.le_add_right s.back.stored.length 1
  rcases q with _ | q | ⟨c, i, a, pw⟩ | ⟨c, i, pw⟩ | ⟨c, i⟩
  · exact ⟨e, z, fun _ => rfl⟩
  · have k := back_keeps (SK := SK) shape b q e
    cases q
    case rekey => exact ⟨e, z, fun _ => rfl⟩
    case finish => exact SP.map (m := 0) (n := 0) k fun _ x => ⟨x.1, x.2.1, fun y => (y _ _ rfl).elim⟩
    all_goals exact SP.map (m := 0) (n := 0) k fun _ x => ⟨x.1, x.2.1, fun _ => x.2.2 (by simp)⟩
  on_goal 3 =>
    simp only [Rear.act]
    cases s.got.lookup i
    · exact ⟨e, z, fun _ => rfl⟩
    · exact SP.map (m := 0) (n := 0) (back_keeps (SK := SK) shape b (.rekey c _) e) fun _ x => ⟨x.1, x.2.1, fun _ => x.2.2 (by simp)⟩
  all_goals
    simp only [Rear.act, Back.begin, Shop.step, Functor.map_map]
    cases s.back.stored[i]?
    · exact ⟨e, z, fun _ => rfl⟩
    · refine SP.map (m := 0) (n := 0) (begin_booked e (en := false) (fun _ => ?_) _) fun _ x => ⟨x, z, fun _ => rfl⟩
      exact SpP.zb (anyP _) fun _ _ => .pure' rfl

include hr
theorem act_new (q) {s : Rear K St} (hb : Booked s.back) (hn : (s.back.stored.map (·.1)).Nodup) (t) :
    Pr ((Rear.act shape b q s).run h t) (fun o => ¬ (o.1.2.back.stored.map (·.1)).Nodup) ≤ s.back.stored.length * (1 / 2 ^ 256) := by
  by_cases hq : ∀ j r, q ≠ .call (.finish j r)
  · refine (pr_eq_zero fun o ho e => e ?_).trans_le zero_le
    rw [(SP.run (act_keeps shape b q hb) (Raid.fits hr) t o ho).2.2 hq]; exact hn
  simp only [not_forall, not_not] at hq
  obtain ⟨j, resp, rfl⟩ := hq
  simp only [Rear.act, Comp.run_map, Pr_map]
  exact back_new shape b hr _ hb hn t

theorem more_run (q) (s : Rear K St) (t) : ∃ D : PMF Bytes, ((more shape b).step q s).run h t = D.bind fun d =>
    (Rear.act shape b q { s with back.decoy := d, drawn := true }).run h t := by
  obtain ⟨bk, _ | _, hu, go⟩ := s <;> simp only [more, Rear.draw]
  · exact ⟨bytes 32, by
      simp only [Bool.false_eq_true, if_false, bind_map_left, run_bind, run_ask, hr, PMF.bind_map, Function.comp_def]⟩
  · exact ⟨.pure bk.decoy, by simp only [if_true, pure_bind, PMF.pure_bind]⟩
end

/-- `more`, won if two stored records are equal. -/
def twice : Game More More.Ans Bool := { more shape b with judge := fun _ s => !(s.back.stored.map (·.1)).Nodup }

theorem twice_le {A : Adv M Leak More More.Ans Bool} {q : ℕ} (hA : Calls A (Sum.elim (fun _ => 1) fun _ => 0) q) :
    (twice shape b).play S hard A true ≤ (q : ℝ≥0∞) ^ 2 / 2 ^ 256 := by
  let g := twice shape b
  have hr := world_rand S hard (M := M)
  have rd : ∀ (x : Unit) (s : g.σ S.CK S.St S.SK × List Leak) (t : M.σ),
      compose (g.handle S hard) M.step (.inr (.inr x)) (s, t) = PMF.pure (s.2, s, t) := fun _ _ _ => PMF.pure_map ..
  rw [Game.play_eq, ← pr_true_eq, Model.run, pr_bind_ex]
  refine ex_le_of_le _ fun t _ => ?_
  have := run_hazard (h := compose (g.handle S hard) M.step) (ε := (q : ℕ) * (1 / 2 ^ 256))
    (fun m s => Booked s.1.1.back ∧ s.1.1.back.stored.length + m ≤ q) (fun s => ¬ (s.1.1.back.stored.map (·.1)).Nodup) ?_ ?_ hA hA
    (({}, []), t) ⟨.nil, by simp⟩ (by simp)
  · refine le_trans (le_of_eq ?_) (this.trans (le_of_eq ?_))
    · rw [Pr_map, run_compose, Pr_map]
      change Pr (((fun o => g.judge o.1 o.2.1) <$> A.sim (g.handle S hard) ({}, [])).run M.step t) _ = _
      rw [Comp.run_map, Pr_map]
      simp [g, twice]
    · simp only [div_eq_mul_inv]; ring
  · rintro (x | x | x) m ⟨s, t⟩ hs - o ho <;> right
    · simp only [compose, Game.handle, Comp.run_map, PMF.map_comp, PMF.mem_support_map_iff] at ho
      obtain ⟨_, -, rfl⟩ := ho
      exact ⟨hs.1, (by simpa using hs.2 : s.1.back.stored.length + m ≤ q)⟩
    · erw [Game.handle_call, PMF.mem_support_map_iff] at ho
      obtain ⟨o, ho, rfl⟩ := ho
      obtain ⟨D, e⟩ := more_run shape b hr x s.1 (s.2, t)
      erw [e, PMF.mem_support_bind_iff] at ho
      obtain ⟨d, -, ho⟩ := ho
      have := SP.run (act_keeps shape b x (s := { s.1 with back.decoy := d, drawn := true }) hs.1) (Raid.fits hr) _ o ho
      simp only [Sum.elim_inr, Sum.elim_inl] at hs ⊢
      exact ⟨this.1, by have := this.2.1; dsimp only at this; omega⟩
    · cases (PMF.mem_support_pure_iff ..).1 (rd .. ▸ ho)
      exact ⟨hs.1, by simpa using hs.2⟩
  · rintro (x | x | x) m ⟨s, t⟩ hs hb
    · refine (pr_eq_zero fun o ho => ?_).trans_le zero_le
      simp only [compose, Game.handle, Comp.run_map, PMF.map_comp, PMF.mem_support_map_iff] at ho
      obtain ⟨_, -, rfl⟩ := ho
      exact hb
    · obtain ⟨D, e⟩ := more_run shape b hr x s.1 (s.2, t)
      erw [Game.handle_call, Pr_map, e, pr_bind_ex]
      refine ex_le_of_le _ fun d _ => ?_
      refine (act_new shape b hr x (s := { s.1 with back.decoy := d, drawn := true }) hs.1 (not_not.1 hb) _).trans ?_
      simp only [Sum.elim_inr, Sum.elim_inl, Nat.cast_one, one_mul] at hs ⊢
      gcongr; omega
    · refine (pr_eq_zero fun o ho => ?_).trans_le zero_le
      cases (PMF.mem_support_pure_iff ..).1 (rd .. ▸ ho)
      exact hb

def Slips (Γ : Played M Leak) (shape : Bytes → Option Shape) (work : Budget → ℕ) (δ : ℕ → ℕ → ℝ≥0∞) : Prop :=
  ∀ x A b, More.weights.Bounds A b → Γ (slip shape x) A true ≤ δ b.calls (work b) + (b.calls : ℝ≥0∞) ^ 2 / 2 ^ 256

theorem slips_of {work δ} (c : Binding (M := M) (fun g => g.play S hard) shape work δ) :
    Slips (M := M) (fun g => g.play S hard) shape work δ := fun x A n hA => by
  have h₁ := play_judge S hard (more shape x) (fun s => s.bad shape) id A
  have h₂ := play_judge S hard (more shape x) (fun s => !(s.back.stored.map (·.1)).Nodup) id A
  have h₃ := play_judge S hard (more shape x) (fun s => (binding shape).judge (SK := Unit) () s.back.shop) (fun _ => ()) A
  rw [id_map] at h₁ h₂
  have hA' : More.weights.Bounds ((fun _ => ()) <$> A) n :=
    ⟨hA.hash.map _, hA.keys.map _, hA.thefts.map _, hA.own.map _, hA.calls.map _, hA.pos⟩
  refine h₁.trans_le ((Pr_mono _ fun o _ h => (Bool.or_eq_true ..).mp h).trans ((Pr_or ..).trans (add_le_add ?_ ?_)))
  · exact h₃.ge.trans ((congrArg (· true) (bound_eq shape x S hard _)).trans_le (c _ n (Front.bounds (books_light x) hA').1))
  · exact h₂.ge.trans (twice_le shape x S hard hA.calls)

end Sylvanite.Pw.Account
