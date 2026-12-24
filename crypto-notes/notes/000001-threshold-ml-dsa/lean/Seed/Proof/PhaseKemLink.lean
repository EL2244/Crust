import Seed.Proof.PhaseKemGuess
/-! # One link: the receiver's key seed and the maker's coins are traded for spare draws -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Phase.Real
open Classical Finset Common
open scoped ENNReal
variable {F : Type} [Field F] {K G Col I V Dg Tl Root Bs Sd Cn EK DK Ct α : Type} {k f : ℕ}
  [Fintype Bs] [Fintype EK] [Fintype Ct] {w : Game F (kinds F Bs EK Ct f) K G Col I V Dg Tl Root k f}
  [Fintype F] [Fintype V] [Fintype Col] [Fintype K] [Nonempty K] [Fintype G] [Nonempty G] [Fintype I]
  [Fintype Tl] [Nonempty Bs] [Fintype Sd] [Nonempty Sd] [Fintype Cn] [Nonempty Cn]
  (kem : Kem Sd Cn EK DK Ct K) (c : Link F f)
def To (sd : Name F f → F → Bs) (a : KeyAt F Bs f) : Prop := a.1.1 = c.1 ∧ a.2 = (c.2.2, sd a.1 c.2.2)
def Lk (sd : Name F f → F → Bs) (a : CoinAt F Bs EK f) : Prop := a.1.1.1 = c.1 ∧ a.2 = (c.2.1, sd a.1.1 c.2.1, c.2.2)
abbrev Spared (w : Game F (kinds F Bs EK Ct f) K G Col I V Dg Tl Root k f) (Sd Cn : Type) := Drawn w Sd Cn × Sd × Cn
/-- The draws with the spare key seed and coins at all places of the link. -/
def mw (ω : Spared w Sd Cn) : Drawn w Sd Cn :=
  ((ω.1.1.1, fun a => if To c ω.1.1.1 a then ω.2.1 else ω.1.1.2.1 a,
    fun a => if Lk c ω.1.1.1 a then ω.2.2 else ω.1.1.2.2 a), ω.1.2)
/-- The call guesses no seed, leaves maker and receiver unexposed, and does not show the maker's seed. -/
def Spares (W : World w Sd Cn) (σ : Scene F w.τ) (u : KCall w.toCore) : Prop := ¬ Guess W σ u ∧
  (∀ p, u = .act (.corrupt p) → c.2.1 ∉ (W.serve σ u).2.exposed ∧ c.2.2 ∉ (W.serve σ u).2.exposed) ∧
  ∀ x, u = .act (.round c.2.1 x) → Showing σ c.2.1 x → (rn σ c.2.1 x).1.1 ≠ c.1
def Live (W : World w Sd Cn) (xs : List (KCall w.toCore)) : Prop := ∀ u ys, u :: ys <:+ xs → Spares c W (W.after ys) u
def Fails (sd : Sd) (m : Cn) : Prop :=
  kem.decaps (kem.keygen sd).2 (kem.encaps (kem.keygen sd).1 m).1 ≠ (kem.encaps (kem.keygen sd).1 m).2
/-- The key seed sd and the coins m fail, or the last call hands their key to H before the link opens. -/
def Struck (W : World w Sd Cn) (sd : Sd) (m : Cn) (xs : List (KCall w.toCore)) : Prop := Fails kem sd m ∨
  ∃ u ys, xs = u :: ys ∧ ¬ c.Open (W.after ys) ∧ u.key = some (kem.encaps (kem.keygen sd).1 m).2
def nameAt (σ : Scene F w.τ) : Option (Name F f) :=
  if h : ∃ n : Name F f, n.1 = c.1 ∧ ∃ ek, (c.2.2, Ctx.name n, Body.join ek) ∈ σ.log then some h.choose else none
def linkRun (σ : Scene F w.τ) : Option w.τ.Run :=
  if h : ∃ r : w.τ.Run, r.1.1 = c.1 ∧ Sent σ r c.2.1 then some h.choose else none
def put {A B : Type} (t : A → B) (o : Option A) (b : B) : (A → B) × B :=
  (fun a => if o = some a then b else t a, (o.map t).getD b)
theorem put_put {A B : Type} (t : A → B) (o : Option A) (b : B) : put (put t o b).1 o (put t o b).2 = (t, b) := by
  rcases o with _ | a
  · simp [put]
  · refine Prod.ext (funext fun a' => ?_) (by simp [put])
    by_cases e : a = a' <;> simp [put, e]
def trade (σ : Scene F w.τ) (ω : Spared w Sd Cn) : Spared w Sd Cn :=
  let p := put ω.1.1.2.1 ((nameAt c σ).map fun n => (n, c.2.2, ω.1.1.1 n c.2.2)) ω.2.1
  let p' := put ω.1.1.2.2 ((linkRun c σ).map fun r => (r, c.2.1, ω.1.1.1 r.1 c.2.1, c.2.2)) ω.2.2
  (((ω.1.1.1, p.1, p'.1), ω.1.2), p.2, p'.2)
theorem trade_trade (σ : Scene F w.τ) (ω : Spared w Sd Cn) : trade c σ (trade c σ ω) = ω := by
  simp only [trade, put_put]
def upTo (W : World w Sd Cn) : List (KCall w.toCore) → List (KCall w.toCore)
  | [] => []
  | u :: xs => if Live c W (u :: xs) then u :: xs else upTo W xs

variable {kem c} {W W' : World w Sd Cn} {σ σ' : Scene F w.τ} {u : KCall w.toCore} {xs ys : List (KCall w.toCore)} {ω : Spared w Sd Cn}
theorem To.eq {sd : Name F f → F → Bs} {a} (e : To c sd a) : ∃ n, a = (n, c.2.2, sd n c.2.2) := ⟨a.1, Prod.ext rfl e.2⟩
theorem Lk.eq {sd : Name F f → F → Bs} {a : CoinAt F Bs EK f} (e : Lk c sd a) :
    ∃ r, a = (r, c.2.1, sd r.1 c.2.1, c.2.2) := ⟨a.1, Prod.ext rfl e.2⟩
theorem Live.mono (h : Live c W xs) (e : ys <:+ xs) : Live c W ys := fun u zs a => h u zs (a.trans e)
theorem live_nil : Live c W [] := fun _ _ a => by simp at a
theorem live_cons : Live c W (u :: xs) ↔ Live c W xs ∧ Spares c W (W.after xs) u :=
  ⟨fun h => ⟨h.mono (List.suffix_cons _ _), h u xs List.suffix_rfl⟩, fun h v ys a =>
    (List.suffix_cons_iff.1 a).elim (fun e => by cases e; exact h.2) (h.1 v ys)⟩
theorem cut_spec : upTo c W xs <:+ xs ∧ Live c W (upTo c W xs) ∧ ∀ ys, ys <:+ xs → Live c W ys → ys <:+ upTo c W xs := by
  induction xs with
  | nil => exact ⟨List.suffix_rfl, live_nil, fun _ a _ => a⟩
  | cons u xs ih =>
    rw [upTo]
    split_ifs with h
    · exact ⟨List.suffix_rfl, h, fun _ a _ => a⟩
    · exact ⟨ih.1.trans (List.suffix_cons _ _), ih.2.1, fun ys a b =>
        (List.suffix_cons_iff.1 a).elim (fun e => absurd (e ▸ b) h) (ih.2.2 ys · b)⟩
theorem cut_congr (h : ∀ ys, ys <:+ xs → (Live c W' ys ↔ Live c W ys)) : upTo c W' xs = upTo c W xs := by
  induction xs with
  | nil => rfl
  | cons u xs ih => rw [upTo, upTo, h _ List.suffix_rfl, ih fun ys a => h ys (a.trans (List.suffix_cons _ _))]
theorem keeps_congr (h : W'.x.1 = W.x.1) : Spares c W' σ u ↔ Spares c W σ u := by
  refine and_congr (not_congr ?_) (and_congr (forall_congr' fun p => forall_congr' fun e => ?_) Iff.rfl)
  · unfold Guess World.Read; rw [h]
  · subst e; rfl
theorem exposed_step (h : ∀ p, u ≠ .act (.corrupt p)) : (W.serve σ u).2.exposed = σ.exposed := by
  rcases u with (p | _ | ⟨j, x⟩ | t) | _ | _ | _
  · exact absurd rfl (h p)
  · rfl
  · rcases step_cases (W := W) (σ := σ) (u := .act (.round j x)) rfl with ⟨-, -, -, h4, -⟩ |
        ⟨_, _, _, _, -, -, -, -, -, e⟩
    · cases e : W.out σ j x with
      | none => exact congrArg Scene.exposed (Host.step_none (host_out.trans e))
      | some o => exact absurd e (h4 _ _ _ rfl)
    · exact e
  · exact Host.fix_exposed
  all_goals rfl
theorem Live.hidden (h : Live c W xs) : c.2.1 ∉ (W.after xs).exposed ∧ c.2.2 ∉ (W.after xs).exposed ∧
    ∀ n : Name F f, n.1 = c.1 → ∀ s, (c.2.1, .name n, .reveal s) ∉ (W.after xs).log := by
  induction xs with
  | nil => exact ⟨notMem_empty _, notMem_empty _, fun _ _ _ => List.not_mem_nil⟩
  | cons u xs ih =>
    obtain ⟨h1, h2⟩ := live_cons.1 h
    obtain ⟨a1, a2, a3⟩ := ih h1
    rw [after_cons, ← and_assoc]
    refine ⟨?_, fun n e s b => (new_reveal b).elim (a3 n e s) fun ⟨x, b1, b2, b3⟩ =>
      h2.2.2 x b1 b2 (Ctx.name.inj b3 ▸ e)⟩
    by_cases e : ∃ p, u = .act (.corrupt p)
    · exact h2.2.1 _ e.choose_spec
    · rw [exposed_step fun p a => e ⟨p, a⟩]; exact ⟨a1, a2⟩
theorem nameAt_eq (h : Sane W σ) {n : Name F f} {t b} (e : n.1 = c.1) (a : (c.2.2, t, b) ∈ σ.log)
    (ht : ctxName t = some n) : nameAt c σ = some n := by
  have hx : ∃ n : Name F f, n.1 = c.1 ∧ ∃ ek, (c.2.2, Ctx.name n, Body.join ek) ∈ σ.log := ⟨n, e, _, h.named _ _ _ a n
      ht⟩
  obtain ⟨e', ek, a'⟩ := hx.choose_spec
  rw [nameAt, dif_pos hx, h.one_name a' a rfl ht (e'.trans e.symm)]
theorem runAt_eq (h : Sane W σ) {r : w.τ.Run} (e : r.1.1 = c.1) (a : Sent σ r c.2.1) : linkRun c σ = some r := by
  have hx : ∃ r : w.τ.Run, r.1.1 = c.1 ∧ Sent σ r c.2.1 := ⟨r, e, a⟩
  obtain ⟨e', d', a'⟩ := hx.choose_spec
  obtain ⟨d, a⟩ := a
  rw [linkRun, dif_pos hx, Ctx.run.inj (h.once _ _ _ _ _ a' a rfl _ rfl _ rfl (e'.trans e.symm))]
theorem key_trade {a : KeyAt F Bs f} (h : To c ω.1.1.1 a → nameAt c σ = some a.1) :
    (mw c (trade c σ ω)).1.2.1 a = ω.1.1.2.1 a := by
  change (if To c ω.1.1.1 a then _ else _) = _
  split_ifs with e
  · obtain ⟨n, rfl⟩ := e.eq
    simp only [trade, put, h e, Option.map_some, Option.getD_some]
  · refine if_neg fun b => e ?_
    obtain ⟨n, b1, rfl⟩ := Option.map_eq_some_iff.1 b
    unfold nameAt at b1
    split_ifs at b1 with hx
    cases b1
    exact ⟨hx.choose_spec.1, rfl⟩
theorem coins_trade {a : CoinAt F Bs EK f} (h : Lk c ω.1.1.1 a → linkRun c σ = some a.1) :
    (mw c (trade c σ ω)).1.2.2 a = ω.1.1.2.2 a := by
  change (if Lk c ω.1.1.1 a then _ else _) = _
  split_ifs with e
  · obtain ⟨n, rfl⟩ := e.eq
    simp only [trade, put, h e, Option.map_some, Option.getD_some]
  · refine if_neg fun b => e ?_
    obtain ⟨n, b1, rfl⟩ := Option.map_eq_some_iff.1 b
    unfold linkRun at b1
    split_ifs at b1 with hx
    cases b1
    exact ⟨hx.choose_spec.1, rfl⟩
theorem Reads.own {o : Op w} (ht : Sane W σ) (h : Reads W σ u o) :
    (∀ n i, o = .pk n i none ∨ (∃ t, o = .dec n i none t) → (i, .name n, .join (W.key n i)) ∈ (W.serve σ u).2.log) ∧
      ∀ ek r i l, o = .enc ek r i none l → Sent (W.serve σ u).2 r i := by
  cases h with
  | pk a b => exact ⟨fun n i e => by
      rcases e with e | ⟨_, e⟩ <;> cases e
      exact logs_join ht a (b.imp_right fun e => by rw [e]; nofun), nofun⟩
  | dec a b => exact ⟨fun n i e => by
      rcases e with e | ⟨_, e⟩ <;> cases e
      exact logs_join ht a (.inr (by rw [b]; nofun)), nofun⟩
  | enc a b => exact ⟨fun n i e => (by rcases e with e | ⟨_, e⟩ <;> cases e), fun _ _ _ _ e => by
      cases e; exact logs_deal ht a b⟩
  | _ => exact ⟨fun n i e => (by rcases e with e | ⟨_, e⟩ <;> cases e), fun _ _ _ _ e => by cases e⟩
theorem alike_trade (hl : Live c (RW kem ω.1) xs) (h : u :: ys <:+ xs) : Akin (RW kem ω.1)
    (RW kem (mw c (trade c ((RW kem ω.1).after xs) ω))) ((RW kem ω.1).after ys) u := by
  have ht := tidy_after (W := RW kem ω.1) (xs := ys)
  have ht' := tidy_after (W := RW kem ω.1) (xs := xs)
  have l1 := later_after (W := RW kem ω.1) h
  have l0 := later_after (W := RW kem ω.1) ((List.suffix_cons _ _).trans h)
  obtain ⟨e1, e2, e3⟩ := hl.hidden
  have rd : ∀ a : KeyAt F Bs f, To c ω.1.1.1 a → (RW kem ω.1).Read ((RW kem ω.1).after ys) a.1 a.2.1 →
      nameAt c ((RW kem ω.1).after xs) = some a.1 := fun t a b => by
    obtain ⟨n, rfl⟩ := a.eq
    exact nameAt_eq ht' a.1 ((b.later l0).resolve_left e2) rfl
  have rd' : ∀ a : CoinAt F Bs EK f, Lk c ω.1.1.1 a → ¬ (RW kem ω.1).Read ((RW kem ω.1).after ys) a.1.1 a.2.1 :=
    fun t a b => by
      obtain ⟨n, rfl⟩ := a.eq
      exact (b.later l0).elim e1 (e3 _ a.1 _)
  refine ⟨fun o ho => ?_, ?_⟩
  · have key : ∀ n i t, (t = none → (i, .name n, .join ((RW kem ω.1).key n i)) ∈ ((RW kem ω.1).after (u :: ys)).log) →
        (∀ s, t = some s → o.at = some (n, i, s)) → (mw c (trade c ((RW kem ω.1).after xs) ω)).1.2.1
        (n, i, (RW kem ω.1).at' n i t) = ω.1.1.2.1 (n, i, (RW kem ω.1).at' n i t) := fun n i t a b =>
      key_trade fun e => by
        rcases t with _ | s
        · cases e.2
          exact nameAt_eq ht' e.1 (l1.log (a rfl)) rfl
        · exact rd _ e (ht.read (ho.shown ht (b s rfl)))
    cases o with
    | pk n i t => exact congrArg (fun s => (kem.keygen s).1) (key n i t
        (fun e => (ho.own ht).1 n i (.inl (e ▸ rfl))) fun _ e => e ▸ rfl)
    | dec n i t d => exact agree_dec rfl (congrArg (fun s => kem.decaps (kem.keygen s).2 d) (key n i t
        (fun e => (ho.own ht).1 n i (.inr ⟨d, e ▸ rfl⟩)) fun _ e => e ▸ rfl))
    | enc ek r i t j =>
      refine agree_enc rfl (congrArg (kem.encaps ek) (coins_trade fun e => ?_))
      rcases t with _ | s
      · cases e.2
        obtain ⟨d, a⟩ := (ho.own ht).2 _ _ _ _ rfl
        exact runAt_eq ht' e.1 ⟨d, l1.log a⟩
      · exact absurd (ht.read (ho.shown ht rfl)) (rd' _ e)
    | vals => exact ⟨rfl, rfl⟩
    | val => exact fun _ _ _ _ => rfl
  · have ng := (hl u ys h).1
    rcases u with (_ | _ | ⟨j, x⟩ | _) | (⟨r, i, s⟩ | b | b | ⟨n, i⟩ | _) | _ | _ <;> try trivial
    · exact fun _ => rfl
    · refine key_trade fun e => rd b e (by_contra fun a => ng ⟨(b.1, b.2.1), ?_, a⟩)
      obtain ⟨n, rfl⟩ := e.eq
      rfl
    · refine coins_trade fun e => absurd ⟨(b.1.1, b.2.1), ?_, rd' b e⟩ ng
      obtain ⟨n, rfl⟩ := e.eq
      rfl
    · exact .inl rfl

variable (kem c) in
def traded (xs : List (KCall w.toCore)) (ω : Spared w Sd Cn) : Spared w Sd Cn :=
  trade c ((RW kem ω.1).after (upTo c (RW kem ω.1) xs)) ω
theorem after_traded (h : ys <:+ xs) (hl : Live c (RW kem ω.1) ys) :
    (RW kem (mw c (traded kem c xs ω))).after ys = (RW kem ω.1).after ys :=
  after_congr (W := RW kem ω.1) rfl fun _ _ a => alike_trade cut_spec.2.1 (a.trans (cut_spec.2.2 ys h hl))
theorem live_traded (h : ys <:+ xs) : Live c (RW kem (mw c (traded kem c xs ω))) ys ↔ Live c (RW kem ω.1) ys := by
  induction ys with
  | nil => exact iff_of_true live_nil live_nil
  | cons u ys ih =>
    have h' := (List.suffix_cons _ _).trans h
    rw [live_cons, live_cons, ih h']
    exact and_congr_right fun a => by rw [after_traded h' a]; exact keeps_congr rfl
theorem struck_le (𝒜 : KAdversary w.toCore Sd Cn α) :
    Tree.prob (fun ω : Spared w Sd Cn => krep kem ω.1) 𝒜 (fun _ ω xs => ∃ ys, ys <:+ xs ∧ Live c (RW kem ω.1) ys ∧
      ∃ r : w.τ.Run, r.1.1 = c.1 ∧ Sent ((RW kem ω.1).after ys) r c.2.1 ∧ (r.2 c.2.2).isSome ∧
        Struck kem c (RW kem ω.1) (ω.1.1.2.1 (r.1, c.2.2, ω.1.1.1 r.1 c.2.2))
          (ω.1.1.2.2 (r, c.2.1, ω.1.1.1 r.1 c.2.1, c.2.2)) ys) ≤
    Tree.prob (fun ω : Spared w Sd Cn => krep kem (mw c ω)) 𝒜 fun _ ω xs => ∃ ys, ys <:+ xs ∧
      Live c (RW kem (mw c ω)) ys ∧ Struck kem c (RW kem (mw c ω)) ω.2.1 ω.2.2 ys := by
  refine Tree.frozen_le _ (fun ω => Live c (RW kem (mw c ω))) _ _ (traded kem c) (fun _ _ _ a b => b.mono a)
    (fun _ => live_nil) (fun _ _ _ a b => b.mono a) (fun _ => live_nil) (fun xs ω ω' e => ?_)
    (fun _ _ _ a => live_traded a) (fun xs ω u ys a b => ?_) (fun xs ω ys a b ⟨r, h1, h2, h3, h4⟩ => ?_) 𝒜
  · have e1 : upTo c (RW kem ω.1) xs = upTo c (RW kem ω'.1) xs :=
      cut_congr fun ys a => (live_traded a).symm.trans (e ▸ live_traded a)
    have e2 : (RW kem ω.1).after (upTo c (RW kem ω.1) xs) = (RW kem ω'.1).after (upTo c (RW kem ω'.1) xs) := by
      rw [← after_traded (xs := xs) cut_spec.1 cut_spec.2.1, ← after_traded (xs := xs) (ω := ω') cut_spec.1
          cut_spec.2.1,
        e, e1]
    unfold traded at e
    rw [← trade_trade c _ ω, e, e2, trade_trade]
  · exact ans_congr (W := RW kem ω.1) rfl fun _ _ a' => alike_trade cut_spec.2.1 (a'.trans (cut_spec.2.2 _ a b))
  · have l := later_after (W := RW kem ω.1) (cut_spec.2.2 _ a b)
    have ht := tidy_after (W := RW kem ω.1) (xs := upTo c (RW kem ω.1) xs)
    obtain ⟨d, h2⟩ := h2
    obtain ⟨r', e, h5⟩ := ht.deal _ _ _ (l.log h2)
    cases e
    obtain ⟨ek, h3⟩ := Option.isSome_iff_exists.1 h3
    have k1 := nameAt_eq ht h1 ((h5 _ _ h3).2.resolve_left cut_spec.2.1.hidden.2.1) rfl
    have k2 := runAt_eq ht h1 ⟨d, l.log h2⟩
    have e1 : (traded kem c xs ω).2.1 = ω.1.1.2.1 (r.1, c.2.2, ω.1.1.1 r.1 c.2.2) := by
      simp only [traded, trade, put, k1, Option.map_some, Option.getD_some]
    have e2 : (traded kem c xs ω).2.2 = ω.1.1.2.2 (r, c.2.1, ω.1.1.1 r.1 c.2.1, c.2.2) := by
      simp only [traded, trade, put, k2, Option.map_some, Option.getD_some]
    rw [e1, e2]
    refine h4.imp_right fun ⟨u, zs, b1, b2, b3⟩ => ⟨u, zs, b1, ?_, b3⟩
    subst b1
    rwa [after_traded ((List.suffix_cons _ _).trans a) (b.mono (List.suffix_cons _ _))]
end Seed.Phase.Real
