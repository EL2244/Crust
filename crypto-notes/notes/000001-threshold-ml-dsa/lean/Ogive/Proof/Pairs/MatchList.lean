import Ogive.Proof.Pairs.MatchListLoop
/-! # List, in the code on names and in the front -/
noncomputable section
namespace Ogive.Pairs.Sym.Fit
open Classical Common Common.Hop
open Function hiding eval
open Ogive.Front (AllListed)
open Ogive.Pairs.Front (InB Hid)
open scoped ENNReal
variable {slots : Bool} {Γ : Setting} {α β : Type} (A : Mat) (s : Pair) (c : Cells slots Γ)

/-! ## The left run alone -/
/-- On sound traces the left run ends in Q. -/
def Goes (p : Below slots Γ α) (l : Trace slots Γ × Written slots Γ) (Q : α → Trace slots Γ × Written slots Γ → Prop) : Prop :=
  ∀ (F : α → Trace slots Γ × Written slots Γ → ℝ≥0∞) (v : ℝ≥0∞), (∀ a l, ¬ Sound l.1 → F a l = 0) → (∀ a l, Sound l.1 → Q a l → F a l ≤ v) →
    val (hostL A s c) F p l ≤ v
namespace Goes
variable {A s c} {ℓ : Trace slots Γ} {T : Written slots Γ} {l : Trace slots Γ × Written slots Γ} {t : Shade slots Γ}
theorem le {p : Below slots Γ α} {q : Named.Below slots Γ β} {κ P} (n : NoDraw q)
    (h : Goes A s c p l fun a l => P a l (evR A s c q κ).1 (evR A s c q κ).2) : Le A s c p l q κ P := fun F F' z e => by
  rw [val_right A s c n]; exact h F _ z fun a l k r => e _ _ _ _ k r
theorem mono {p : Below slots Γ α} {Q Q'} (h : Goes A s c p l Q) (i : ∀ a l, Sound l.1 → Q a l → Q' a l) : Goes A s c p l Q' :=
  fun F v z e => h F v z fun a l k r => e a l k (i a l k r)
theorem bind {x : Code slots Γ α} {f : α → Code slots Γ β} {Q} (h : Goes A s c (x t) l fun r l => Goes A s c (f r.1 r.2) l Q) : Goes A s c ((x >>= f) t) l Q :=
  fun F v z e => (val_seq _ (x t) (fun r => f r.1 r.2) F l).trans_le (h _ v (fun _ => val_zero A s c z _) fun _ _ _ r => r F v z e)
theorem map {p : Below slots Γ α} {j : α → β} {Q} (h : Goes A s c p l fun r => Q (j r)) : Goes A s c (j <$> p) l Q :=
  fun F v z e => (val_seq _ p (fun r => Pure.pure (j r)) F l).trans_le (h _ v (fun _ l k => (val_ret ..).trans (z _ l k)) fun _ l k r => (val_ret ..).trans_le (e _ l k r))
theorem quiet {x : Code slots Γ α} {Q} (n : Hush x) (h : Sound (asked (said A s c T) (x t) ++ ℓ) → Q (eval (said A s c T) (x t)) (asked (said A s c T) (x t) ++ ℓ, T)) :
    Goes A s c (x t) (ℓ, T) Q := fun F v z e => (val_left A s c (n t) z ℓ T).trans <| by
  by_cases k : Sound (asked (said A s c T) (x t) ++ ℓ); exacts [e _ _ k (h k), (z _ _ k).trans_le zero_le]
theorem unlock {L Q} (h : Q ((), t) (.unlock L :: ℓ, wrote A s c T L)) : Goes A s c (op (.unlock L) t) (ℓ, T) Q := fun F v z e => by
  rw [code_op, val_ask, hostL_unlock, avg_pure, val_ret]
  by_cases k : Sound (.unlock L :: ℓ); exacts [e _ _ k h, (z _ _ k).trans_le zero_le]
theorem step {x : Code slots Γ (Option α)} {f : α → OptionT (Code slots Γ) β} {Q}
    (h : Goes A s c (x t) l fun r l => r.1.elim (Q (none, r.2) l) fun a => Goes A s c ((f a).run r.2) l Q) : Goes A s c ((OptionT.mk x >>= f).run t) l Q :=
  fun F v z e => (val_seq _ (x t) _ F l).trans_le (h _ v (fun _ => val_zero A s c z _) fun
    | (none, _), _, k, r => (val_ret ..).trans_le (e _ _ k r) | (some _, _), _, _, r => r F v z e)
theorem codeMap {x : Code slots Γ α} {j : α → β} {Q} (h : Goes A s c (x t) l fun r => Q (j r.1, r.2)) : Goes A s c ((j <$> x) t) l Q := code_map j ▸ map h
theorem lift {x : Code slots Γ α} {Q} (h : Goes A s c (x t) l fun r => Q (some r.1, r.2)) : Goes A s c ((OptionT.lift x).run t) l Q :=
  bind (h.mono fun _ ⟨_, _⟩ _ r => quiet (.pure _) fun _ => r)
end Goes
theorem only_run {W : Op slots Γ → Prop} (w : ∀ z, W (.pub z)) (p : Pairs.Code slots Γ α) (t) : Only W (run p t) := by
  induction p generalizing t with
  | ret a => trivial
  | draw q k ih => exact fun b => ih b t
  | ask z k ih =>
    have e : Only W (look z t) := by rcases z with y | z <;> exact ⟨w _, fun _ => trivial⟩
    exact e.bind fun r => ih r.1 r.2
theorem idle_via (pid) (S : Seats slots Γ) (p x u t) : Only Idle (via pid S p x u t) := by
  unfold via; split_ifs
  · exact only_run (fun _ => trivial) _ _
  · refine ⟨trivial, fun y => ?_⟩
    show Only Idle ((if x + y ≠ 0 then _ else _ : Code slots Γ Key) t)
    split_ifs
    exacts [⟨trivial, fun _ => ⟨trivial, fun _ => trivial⟩⟩, ⟨trivial, fun _ => trivial⟩]

/-! ## The opening -/
variable {t t' : Shade slots Γ} {ℓ : Trace slots Γ} {T : Written slots Γ} {κ : Named.Deep slots Γ}
theorem opening_goes (rest pid) (S : Seats slots Γ) (d₁) (L : Listed (After slots Γ)) (h : Low s c t ℓ T t' κ) (key : κ.1.key = some rest) (len : L.mu.length = 64) :
    Goes A s c (opening A (image A s + image A rest) rest pid S d₁ L t) (ℓ, T) fun r l => ∃ t₂ κ₂,
      evR A s c ((Named.run (each 2 (coinOf pid S d₁)) >>= fun coin => (Named.place pid S d₁ L.mu coin (also A rest S) L.places 0).run) t') κ = ((some r.1, t₂), κ₂) ∧
        κ₂.1.key = κ.1.key ∧ Low s c r.2 l.1 l.2 t₂ κ₂ := by
  obtain ⟨t₁, u, e, h₁⟩ := h.right A (p := each 2 (coinOf pid S d₁)) (.each fun _ => wide_noCommit.coinOf trivial _)
  rw [← (h.tabs.keeps A s c).coin] at e
  have o : Only NoCommit (coinOf pid S d₁ (hidden Γ + 1)) := wide_noCommit.coinOf trivial _
  refine .bind (.quiet (.run (noDraw_coinOf _ _ _ _)) fun _ => ?_)
  rw [eval_run t (said_pub A s c T), asked_run t (said_pub A s c T)]
  refine .bind (.quiet (.mark _) fun _ => .bind (.quiet (hush_place _ _ _ _ _ _ _ _ _ _) fun k => ?_))
  have h₂ := ((h₁.left (o.asked (shown c T))).trace (idle_pubs (asked (shown c T) (coinOf pid S d₁ (hidden Γ + 1))))).cons
    (x := .mark (.known d₁ (eval (shown c T) (coinOf pid S d₁ (hidden Γ + 1)))))
  obtain ⟨t₂, κ₂, e₂, k₂, h₃⟩ := loop A s c rest pid S d₁ _ L.mu h.tabs len L.places 0 _ _ _ _ h₂ key k
  rw [Nat.zero_add] at h₃
  refine .bind (.unlock (.bind (.quiet (.mark _) fun _ => .quiet (.pure _) fun _ => ⟨t₂, κ₂, ?_, k₂, (h₃.cons).cons⟩)))
  rw [evR_codeBind, e]; exact e₂

/-! ## The reply -/
/-- The half and across of the place p, as real code. -/
def told (pid : Hash) (S : Seats slots Γ) (p : Fin 4) (x : Key) (d₁ : Hash) : Pairs.Code slots Γ (Key × Key) := do
  pure (← halfOf pid S d₁ (groupOf p) p, ← H (.across (← taken pid S p x) d₁))
theorem told_only {W : Ora slots Γ → Prop} (w : Wide W) (k : ∀ y, W (onF y)) (pid S p x d₁) : Only W (told pid S p x d₁) :=
  (w.halfOf (k _) _ _).bind fun _ => (only_taken (k _)).bind fun y => (w.H (x := .across y d₁) trivial).bind fun _ => trivial
theorem tail_goes {σ : Type} (i pid) (S : Seats slots Γ) (p x d₁) (y : σ) (h : Low s c t ℓ T t' κ) :
    Goes A s c ((do
      mark (.listed i d₁)
      let half ← if groupOf p = hidden Γ then op (.get (.str pid S (.half d₁ (S p)))) else run (halfOf pid S d₁ (groupOf p) p)
      pure ((half, ← via pid S p x (.across d₁)), y) : Code slots Γ ((Key × Key) × σ)) t) (ℓ, T) fun r l =>
      r.1 = (eval (shown c T) (told pid S p x d₁), y) ∧ Low s c r.2 l.1 l.2 t' κ := by
  have a := h.tabs.agrees A (s := s)
  have last {t ℓ} (half : Key) (e : half = eval (shown c T) (halfOf pid S d₁ (groupOf p) p)) (h : Low s c t ℓ T t' κ) :
      Goes A s c ((do pure ((half, ← via pid S p x (.across d₁)), y) : Code slots Γ ((Key × Key) × σ)) t) (ℓ, T) fun r l =>
        r.1 = (eval (shown c T) (told pid S p x d₁), y) ∧ Low s c r.2 l.1 l.2 t' κ := by
    refine .bind (.quiet (.via _ _ _ _ _) fun _ => .quiet (.pure _) fun _ => ⟨?_, h.grows A ((reach_noCommit S).via a.pub pid p x _) ((idle_via ..).asked _)⟩)
    rw [eval_codePure, a.via, e]; simp only [told, eval_bind, eval_pure]; rfl
  refine .bind (.quiet (.mark _) fun _ => ?_)
  dsimp only [eval_mark, asked_mark]; split_ifs with g
  · exact .bind (.quiet (.op _) fun _ => last _ (by rw [g]; exact a.keeps.half pid S d₁ _) (h.cons.cons))
  · refine .bind (.quiet (.run (noDraw_halfOf _ _ _ _ _)) fun _ => ?_)
    rw [eval_run _ a.pub, asked_run _ a.pub]
    exact last _ rfl ((h.cons.left ((wide_noCommit.halfOf (c := groupOf p) trivial d₁ p).asked _)).trace (idle_pubs _))
theorem eval_list₂ (G : Table slots Γ) (v : Vals slots Γ) (k : Keeper slots Γ) (pk r) : eval G (Pairs.list (k.map (After.read v)) pk r).run =
    (eval G (Ogive.list pk k r (·.string.isSome) fun _ => ⟨r.w, none, r.pid, r.S, none, fun _ => none, fun _ => none⟩).run).map fun x =>
      (eval G (told r.pid x.2.1.S x.2.1.p (x.2.1.more.string.getD 0) x.1), x.1, x.2.2.map (After.read v)) := by
  have e : Ogive.list pk (k.map (After.read v)) r (·.string.isSome) (fun _ => ⟨r.w, none⟩) = _ :=
    list_map (After.read v) k pk r (·.string.isSome) fun _ => ⟨r.w, none, r.pid, r.S, none, fun _ => none, fun _ => none⟩
  rw [Pairs.list, e, eval_optionBind, eval_optionMap]
  rcases eval G (Ogive.list pk k r _ _).run with _ | ⟨d, P, k'⟩
  · rfl
  · simp only [Option.map_some, Option.bind_some, eval_up, told, eval_bind, eval_pure]
theorem firm_list (a : Rho × Mat) (i r rest) {φ : Front.State slots Γ} (e : φ.key = some fun _ => rest) : Firm (Named.answer a (.list i r) φ) := by
  simp only [Named.answer, e, need_some]
  exact .orElse <| .optionBind (.run (Pairs.noDraw_list _ _ _)) fun ⟨_, _, _⟩ => .lift <| .ite
    (.bind (.elim (.pure _) fun _ => .bind (.run (noDraw_each fun _ => noDraw_coinOf _ _ _ _)) fun _ => firm_place _ _ _ _ _ _ _ _ _) fun _ => .pure _)
    (.bind (.pure _) fun _ => .pure _)
theorem holdsList : HoldsList := by
  rintro slots Γ a s c (_ | x) ⟨σ, t⟩ ⟨ℓ, T⟩ ⟨φ, t'⟩ κ hx ⟨up, low⟩
  · exact hx.elim
  cases x with
  | list i r => ?_
  | _ => exact hx.elim
  refine Le.map ?_
  dsimp only at up low
  rcases key : σ.key with _ | rest
  · have e : φ.key = none := by rw [up.key, key]; rfl
    simp only [answer, listAt, Named.answer, key, e]
    exact Le.pure fun _ => ⟨rfl, .inr ⟨up, low⟩⟩
  have e : φ.key = some fun _ => rest := by rw [up.key, key]; rfl
  have ck : κ.1.key = some rest := up.core.trans key
  refine Goes.le (firm_list a i r rest e t') ?_
  obtain ⟨t₁, u, e₁, h₁⟩ := low.right a.2 (p := (Pairs.list ((σ.keepers i).map (After.read (held a.2 s c))) (.of a (image a.2 s + image a.2 rest)) r).run)
    (.step (wide_noCommit.list _ _ _ _ _) fun ⟨d, _, _⟩ => .lift ((wide_noCommit.halfOf trivial _ _).bind fun _ => (only_taken trivial).bind fun y =>
      (wide_noCommit.H (x := .across y d) trivial).bind fun _ => trivial))
  rw [eval_list₂] at e₁
  simp only [answer, listAt, Named.answer, key, e, need_some, (up.keyed rest key).2.1, up.keepers, evR_orElse, evR_stepBind, evR_stepMk, e₁, sumOf]
  refine .map (.step (.quiet (.run (Ogive.noDraw_list _ _ _ _ _)) fun _ => ?_))
  rw [eval_run t (said_pub a.2 s c T), asked_run t (said_pub a.2 s c T)]
  have h₂ := (h₁.left ((wide_noCommit.list (.of a (image a.2 s + image a.2 rest)) (σ.keepers i) r (·.string.isSome)
    fun _ => (⟨r.w, none, r.pid, r.S, none, fun _ => none, fun _ => none⟩ : After slots Γ)).asked (shown c T))).trace (idle_pubs (asked (shown c T)
      (Ogive.list (.of a (image a.2 s + image a.2 rest)) (σ.keepers i) r (·.string.isSome)
        fun _ => (⟨r.w, none, r.pid, r.S, none, fun _ => none, fun _ => none⟩ : After slots Γ)).run))
  generalize grown _ t _ = t₂, List.map Op.pub _ ++ ℓ = ℓ₂ at h₂ ⊢
  generalize hv : eval (shown c T) (Ogive.list _ (σ.keepers i) r _ _).run = o
  rcases o with _ | ⟨d₁, P, k⟩
  · exact ⟨rfl, .inr ⟨up, h₂⟩⟩
  obtain ⟨L, ad, -, -, hk⟩ := (eval_list _ _).1 hv
  generalize hmu : eval (shown c T) (digest fips _ r.msg) = mu at hk
  have len : mu.length = 64 := by rw [← hmu, eval_digest]; simp only [take, List.length_take, List.length_ofFn]; omega
  have lists : k.lists d₁ = some ⟨r.pid, mu, L, r.w, none, r.pid, r.S, none, fun _ => none, fun _ => none⟩ := by
    rw [hk]; simp only [Keeper.listed, Keeper.setList, update_self]
  have tidy : Tidy i k := by
    have n := (up.tidy i).setList d₁ (o := some ⟨r.pid, mu, L, r.w, none, r.pid, r.S, none, fun _ => none, fun _ => none⟩) <| by
      rintro _ ⟨⟩
      exact ⟨(up.tidy i).1 _ _ ad.1, rfl, fun P' e => by cases ad.1.symm.trans e; exact ad.2.1.2.2.1.symm, nofun, fun _ => rfl, fun _ => ⟨rfl, fun _ => rfl⟩⟩
    rw [hk]; unfold Keeper.listed; simp only [Tidy, Neat, Keeper.setList] at n ⊢; exact n
  have upper (live : Option (List Bool)) : Upper a.2 s c
      ⟨σ.dealt, some rest, σ.runs, σ.attempts, update σ.keepers i k, ⟨i, d₁, r⟩ :: σ.log, update σ.live d₁ live⟩
      ⟨⟨φ.dealt, some fun _ => rest, φ.runs, φ.attempts, update (fun i => (σ.keepers i).map (After.read (held a.2 s c))) i (k.map (After.read (held a.2 s c))),
        ⟨i, d₁, r⟩ :: σ.log⟩, image a.2 s, update φ.live d₁ live⟩ (some rest) :=
    have w := up.at a.2 i tidy fun e => by rw [key] at e; cases e
    ⟨up.dealt, up.runs, up.attempts, rfl, by rw [up.live], by rw [← up.keepers]; exact w.keepers, rfl, rfl,
      fun r e => by cases e; exact ⟨(up.keyed _ key).1, rfl, (up.keyed _ key).2.2⟩, nofun, w.tidy⟩
  simp only [Option.map_some, Option.elim_some, evR_stepLift, Keeper.map_lists, lists, up.log]
  refine .lift (.bind (.quiet (.seated _ _ _ _) fun _ => .bind (.quiet (.mark _) fun _ => ?_)))
  have h₃ := (h₂.grows a.2 (Reach.seated r.pid P.p i (S := P.S)) (by simp [seated, Idle])).cons (x := .mark (.home d₁ r.pid P.S))
  have same {T' t₃} (h : Tabs c T' t₃) := (h.congr c low.tabs (told_only wide_unwritten (fun _ => trivial) r.pid P.S P.p (P.more.string.getD 0) d₁)).1
  simp only [eval_mark, asked_mark, List.singleton_append]
  generalize (eval (said a.2 s c T) (seated i r.pid P.S P.p t₂)).2 = t₃, asked (said a.2 s c T) (seated i r.pid P.S P.p t₂) ++ ℓ₂ = ℓ₃ at h₃ ⊢
  by_cases all : AllListed (⟨i, d₁, r⟩ :: σ.log) r.S d₁
  · simp only [if_pos all]
    refine Goes.bind (Goes.codeMap ?_)
    refine (opening_goes a.2 s c rest r.pid r.S d₁ ⟨r.pid, mu, L, r.w, none, r.pid, r.S, none, fun _ => none, fun _ => none⟩ h₃ ck len).mono ?_
    rintro ⟨live, t₃⟩ ⟨ℓ₃, T₃⟩ - ⟨t₄, κ₄, e₄, k₄, h₄⟩
    refine (tail_goes a.2 s c i r.pid P.S P.p _ d₁ _ h₄).mono ?_
    rintro ⟨y, t₅⟩ l₅ - ⟨rfl, h₅⟩
    rw [evR_codeBind]
    erw [e₄]
    exact ⟨congrArg some (same h₄.tabs), .inr ⟨(k₄.trans ck).symm ▸ upper _, h₅⟩⟩
  · simp only [if_neg all, pure_bind]
    refine (tail_goes a.2 s c i r.pid P.S P.p _ d₁ _ h₃).mono ?_
    rintro ⟨y, t₅⟩ l₅ - ⟨rfl, h₅⟩
    exact ⟨rfl, .inr ⟨ck.symm ▸ upper _, h₅⟩⟩
end Ogive.Pairs.Sym.Fit
