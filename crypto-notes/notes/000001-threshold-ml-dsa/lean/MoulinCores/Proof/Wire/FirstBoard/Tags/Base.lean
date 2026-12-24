import MoulinCores.Proof.Wire.FirstBoard.Defs
import MoulinCores.Proof.Wire.FirstBoard.Guess

/-! # Tags: code that reads neither tag keys nor kept entries, and facts on the record -/
noncomputable section
namespace MoulinCores.Wire.First.Mid.Tagged
open Common Common.KeyOnly SeedEngine Finset Function Classical
open scoped ENNReal

/-! ## Programs that read some cells only -/
section Reads
variable {Z α β : Type} {V : Z → Type} {ν : (z : Z) → PMF (V z)}
def Reads (A : Z → Prop) : Prog Z V α → Prop
  | .ret _ => True
  | .draw _ k => ∀ b, Reads A (k b)
  | .ask z k => A z ∧ ∀ v, Reads A (k v)
theorem Reads.bind {A : Z → Prop} {p : Prog Z V α} {f : α → Prog Z V β} (hp : Reads A p) (hf : ∀ a, Reads A (f a)) : Reads A (p >>= f) := by
  induction p with
  | ret a => exact hf a
  | draw l k ih => exact fun b => ih b (hp b)
  | ask z k ih => exact ⟨hp.1, fun v => ih v (hp.2 v)⟩
theorem Reads.map {A : Z → Prop} {p : Prog Z V α} (f : α → β) (hp : Reads A p) : Reads A (f <$> p) := hp.bind fun _ => trivial
theorem Reads.pure {A : Z → Prop} (a : α) : Reads A (pure a : Prog Z V α) := trivial
theorem Reads.sample {A : Z → Prop} (l : PMF α) : Reads A (sample l : Prog Z V α) := fun _ => trivial
theorem Reads.call {A : Z → Prop} {z : Z} (h : A z) : Reads A (call z : Prog Z V (V z)) := ⟨h, fun _ => trivial⟩
theorem Reads.ite {A : Z → Prop} {c : Prop} {_ : Decidable c} {p q : Prog Z V α} (hp : Reads A p) (hq : Reads A q) :
    Reads A (if c then p else q) := by split_ifs <;> assumption
theorem Reads.mono {A A' : Z → Prop} (h : ∀ z, A z → A' z) {p : Prog Z V α} (hp : Reads A p) : Reads A' p := by
  induction p with
  | ret a => trivial
  | draw l k ih => exact fun b => ih b (hp b)
  | ask z k ih => exact ⟨h z hp.1, fun v => ih v (hp.2 v)⟩
theorem ro_eq (z : Z) (T : Tab V) : ro ν z T = ((T z).elim (ν z) .pure).map fun v => (v, update T z (some v)) := by
  rcases h : T z with _ | v
  · exact ro_none ν h
  · rw [ro_some ν h, Option.elim_some, PMF.pure_map, ← h, update_eq_self]
theorem ro_has {z : Z} {T : Tab V} {r : V z × Tab V} (hr : r ∈ (ro ν z T).support) : r.2 z = some r.1 := by
  rw [(mem_ro ν hr).1, update_self]
theorem ro_off {z y : Z} {T : Tab V} {r : V z × Tab V} (hr : r ∈ (ro ν z T).support) (h : y ≠ z) : r.2 y = T y := by
  rw [(mem_ro ν hr).1, update_of_ne h]
theorem ro_grow {z y : Z} {T : Tab V} {r : V z × Tab V} (hr : r ∈ (ro ν z T).support) {w} (h : T y = some w) : r.2 y = some w := by
  by_cases e : y = z
  · subst e; rw [ro_has hr, (mem_ro ν hr).2 w h]
  · rw [ro_off hr e, h]
theorem ro_fresh {z : Z} {T : Tab V} (h : T z = none) :
    Coupled (fun r x => r.1 = x ∧ r.2 z = some x ∧ ∀ y, y ≠ z → r.2 y = T y) 1 0 (ro ν z T) (ν z) := by
  rw [ro_none ν h]
  have := coupled_maps (Rel := fun (r : V z × Tab V) x => r.1 = x ∧ r.2 z = some x ∧ ∀ y, y ≠ z → r.2 y = T y) (ν z)
    (f := fun x => (x, update T z (some x))) (g := id) fun x _ => ⟨rfl, update_self z (some x) T, fun z hz => update_of_ne hz _ _⟩
  rwa [PMF.map_id] at this
theorem ro_fresh' {z : Z} {T : Tab V} (h : T z = none) :
    Coupled (fun x r => r.1 = x ∧ r.2 z = some x ∧ ∀ y, y ≠ z → r.2 y = T y) 1 0 (ν z) (ro ν z T) := by
  rw [ro_none ν h]
  have := coupled_maps (Rel := fun x (r : V z × Tab V) => r.1 = x ∧ r.2 z = some x ∧ ∀ y, y ≠ z → r.2 y = T y) (ν z)
    (g := fun x => (x, update T z (some x))) (f := id) fun x _ => ⟨rfl, update_self z (some x) T, fun z hz => update_of_ne hz _ _⟩
  rwa [PMF.map_id] at this
theorem unif_update [Fintype α] [DecidableEq α] [Fintype β] [Nonempty β] (i : α) :
    unif (α → β) = (unif β).bind fun x => (unif (α → β)).map (update · i x) := by
  refine ext_mean fun g => ?_
  let e : Equiv.Perm (β × (α → β)) := Involutive.toPerm (fun x => (x.2 i, update x.2 i x.1)) fun x => by simp
  have := mean_unif_equiv e fun x => g x.2
  rw [mean_unif_prod, mean_unif_prod] at this
  simp only [mean_bind, mean_map]
  exact (mean_const (unif β) _).symm.trans this.symm
/-- Two reads of a cell are one. -/
theorem call_twice (z : Z) (g : V z → V z → α) (T : Tab V) :
    lawWith (ro ν) (call z >>= fun x => g x <$> call z) T = lawWith (ro ν) ((fun x => g x x) <$> call z) T := by
  rw [lawWith_seq, lawWith_map, lawWith_call, ro_eq, PMF.bind_map, PMF.map_comp, PMF.map]
  refine congrArg _ (funext fun K => ?_)
  simp only [Function.comp, lawWith_map, lawWith_call]
  rw [ro_some ν (update_self ..), PMF.pure_map]
/-- The tables `U` and `U'` after a run from `T` and `T'` that reads cells in `A` alone. -/
structure After (A : Z → Prop) (T T' U U' : Tab V) : Prop where
  same : ∀ z, A z → U z = U' z
  left : ∀ z, ¬ A z → U z = T z
  right : ∀ z, ¬ A z → U' z = T' z
  grow : ∀ z v, T z = some v → U z = some v
theorem reads_coupled {A : Z → Prop} {q : Prog Z V α} (hq : Reads A q) {T T' : Tab V} (h : ∀ z, A z → T z = T' z) :
    Coupled (fun r r' => r.1 = r'.1 ∧ After A T T' r.2 r'.2) 1 0 (lawWith (ro ν) q T) (lawWith (ro ν) q T') := by
  suffices H : ∀ U U', After A T T' U U' →
      Coupled (fun r r' => r.1 = r'.1 ∧ After A T T' r.2 r'.2) 1 0 (lawWith (ro ν) q U) (lawWith (ro ν) q U') from
    H T T' ⟨h, fun _ _ => rfl, fun _ _ => rfl, fun _ _ e => e⟩
  intro U U' k
  induction q generalizing U U' with
  | ret a => exact Coupled.pure ⟨rfl, k⟩
  | draw l f ih => exact coupled_binds l fun b _ => ih b (hq b) U U' k
  | ask z f ih =>
    refine coupled_seq (Rel := fun r r' => r.1 = r'.1 ∧ After A T T' r.2 r'.2) ?_ ?_
    · rw [ro_eq, ro_eq, k.same z hq.1]
      refine coupled_maps _ fun v hv => ⟨rfl, fun y hy => ?_, fun y hy => ?_, fun y hy => ?_, fun y w e => ?_⟩
      · by_cases e : y = z
        · subst e; simp
        · dsimp only; rw [update_of_ne e, update_of_ne e, k.same y hy]
      · dsimp only; rw [update_of_ne (by rintro rfl; exact hy hq.1), k.left y hy]
      · dsimp only; rw [update_of_ne (by rintro rfl; exact hy hq.1), k.right y hy]
      · by_cases a : y = z
        · subst a
          rw [← k.same y hq.1, k.grow y w e] at hv
          simpa using hv
        · dsimp only; rw [update_of_ne a, k.grow y w e]
    · rintro ⟨v, W⟩ ⟨_, W'⟩ ⟨rfl, k'⟩
      exact ih v (hq.2 v) W W' k'
theorem reads_off {A : Z → Prop} {q : Prog Z V α} (hq : Reads A q) (T : Tab V) :
    ∀ r ∈ (lawWith (ro ν) q T).support, ∀ z, ¬ A z → r.2 z = T z := by
  induction q generalizing T with
  | ret a => intro r hr; rw [mem_lawWith_pure.1 hr]; exact fun _ _ => rfl
  | draw l f ih =>
    intro r hr
    obtain ⟨b, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    exact ih b (hq b) T r hr
  | ask y f ih =>
    intro r hr z hz
    obtain ⟨b, hb, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    rw [ih b.1 (hq.2 _) b.2 r hr z hz, (mem_ro ν hb).1, update_of_ne (by rintro rfl; exact hz hq.1)]
theorem coupled_and {Rel : α → β → Prop} {μ : PMF α} {μ' : PMF β} (c : Coupled Rel 1 0 μ μ') {P : β → Prop} (h : ∀ b ∈ μ'.support, P b) :
    Coupled (fun a b => Rel a b ∧ P b) 1 0 μ μ' := fun F F' h1 hF => by
  rw [mean_congr μ' (g := F') (g' := fun b => if P b then F' b else 1) fun b hb => (if_pos (h b hb)).symm]
  refine c F _ h1 fun a b r => ?_
  split_ifs with e
  exacts [hF a b ⟨r, e⟩, h1 a]
theorem coupled_pairs {γ δ δ' : Type} {μ : PMF α} {ρ : α → PMF β} {μ' : PMF γ} {Rel : α × β → γ → Prop}
    (c : Coupled Rel 1 0 (μ.bind fun u => (ρ u).map (u, ·)) μ') {g : α → β → δ} {g' : γ → δ'} {Rel₂ : δ → δ' → Prop}
    (h : ∀ a b c, Rel (a, b) c → Rel₂ (g a b) (g' c)) : Coupled Rel₂ 1 0 (μ.bind fun u => (ρ u).map (g u)) (μ'.map g') := by
  have := Coupled.map (f := fun x : α × β => g x.1 x.2) (g := g') (Rel := Rel₂) (c.mono (fun x c r => h x.1 x.2 c r) le_rfl le_rfl)
  simpa only [PMF.map_bind, PMF.map_comp, Function.comp_def] using this
theorem coupled_pairs' {γ δ δ' : Type} {μ : PMF α} {ρ : α → PMF β} {μ' : PMF γ} {Rel : γ → α × β → Prop}
    (c : Coupled Rel 1 0 μ' (μ.bind fun u => (ρ u).map (u, ·))) {g : α → β → δ} {g' : γ → δ'} {Rel₂ : δ' → δ → Prop}
    (h : ∀ a b c, Rel c (a, b) → Rel₂ (g' c) (g a b)) : Coupled Rel₂ 1 0 (μ'.map g') (μ.bind fun u => (ρ u).map (g u)) := by
  have := Coupled.map (g := fun x : α × β => g x.1 x.2) (f := g') (Rel := Rel₂) (c.mono (fun c x r => h x.1 x.2 c r) le_rfl le_rfl)
  simpa only [PMF.map_bind, PMF.map_comp, Function.comp_def] using this
/-- A uniform value with a part replaced along an involution. -/
theorem coupled_invol [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] (f : α × β → α × β) (hf : Involutive f) :
    Coupled (fun (x : α × β) u => (f x).1 = u) 1 0 ((unif α).bind fun a => (unif β).map (a, ·)) (unif α) := fun F F' _ hF => by
  rw [one_mul, add_zero, mean_bind]
  simp only [mean_map]
  calc mean (unif α) (fun a => mean (unif β) fun b => F (a, b)) ≤ mean (unif α) fun a => mean (unif β) fun b => F' (f (a, b)).1 :=
        mean_mono _ fun a _ => mean_mono _ fun b _ => hF _ _ rfl
    _ = mean (unif (α × β)) fun x => F' (f x).1 := (mean_unif_prod fun x => F' (f x).1).symm
    _ = mean (unif (α × β)) fun x => F' x.1 := mean_unif_equiv hf.toPerm fun x => F' x.1
    _ = mean (unif α) F' := by rw [mean_unif_prod]; simp only [mean_const]
theorem coupled_invol' [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] (f : α × β → α × β) (hf : Involutive f) :
    Coupled (fun u (x : α × β) => u = (f x).1) 1 0 (unif α) ((unif β).bind fun b => (unif α).map (·, b)) := fun F F' _ hF => by
  rw [one_mul, add_zero, mean_bind]
  simp only [mean_map]
  calc mean (unif α) F = mean (unif (α × β)) fun x => F x.1 := by rw [mean_unif_prod]; simp only [mean_const]
    _ = mean (unif (α × β)) fun x => F (f x).1 := (mean_unif_equiv hf.toPerm fun x => F x.1).symm
    _ ≤ mean (unif (α × β)) F' := mean_mono _ fun x _ => hF _ _ rfl
    _ = mean (unif β) fun b => mean (unif α) fun a => F' (a, b) := by rw [mean_unif_prod, mean_comm]
end Reads

variable {p : Profile} {R : Rings p} {panel : p.Crew → Finset p.Party} {C C' : Finset p.Party}
/-- The cell of a kept entry, and that of the tag keys. -/
abbrev ownAt (a : Name) (v : View) (j : p.Party) : Z R := .inl (.inr (.own a v j))
abbrev keysAt : Z R := .inr .tagKeys
def NoOwn (z : Z R) : Prop := ∀ a v j, z ≠ ownAt a v j
def Quiet (z : Z R) : Prop := NoOwn z ∧ z ≠ keysAt
theorem noOwn_table (z : Table R) : NoOwn (R := R) (.inr z) := fun _ _ _ e => by cases e
theorem reads_look {z : Table R} (h : z ≠ .tagKeys) : Reads Quiet (look z : Run R _) :=
  Reads.call ⟨noOwn_table z, fun e => h (by cases e; rfl)⟩
theorem reads_sums (J : Job R) : Reads Quiet (sums panel C C' J) := by
  have d (y : Lot) : Reads Quiet (deposit y : Run R _) := (reads_look (by simp)).map _
  exact ((d _).map _).bind fun _ => ((d _).map _).bind fun _ => ((d _).map _).bind fun _ => trivial
theorem reads_cover (c : p.Crew) (ξ : Twin R) (j : p.Party) (l : Label R) (m : l.Msg) : Reads Quiet (cover c ξ j l m : Run R _) := by
  cases l with
  | answer a v e => exact (reads_look (by simp)).bind fun _ => (reads_look (by simp)).bind fun _ => trivial
  | _ => trivial

/-! ## Calls that treat no tag -/
/-- The notes agree but for the entries that signers keep. -/
structure Near (M M' : Notes R) : Prop where
  who : M.who = M'.who
  set : M.set = M'.set
  sent : ∀ (l : Label R) i, l.shown i (M.sent l i) = l.shown i (M'.sent l i)
theorem Near.refl (M : Notes R) : Near M M := ⟨rfl, rfl, fun _ _ => rfl⟩
theorem Near.noted {M M' : Notes R} (h : Near M M') (j : p.Party) (l : Label R) {y y' : l.Msg} (e : l.shown j y = l.shown j y') :
    Near (noted M j l y) (noted M' j l y') := by
  refine ⟨by simp only [Mid.noted, h.who], h.set, fun l' i => ?_⟩
  simp only [Mid.noted]
  by_cases a : l' = l
  · subst a
    rw [update_self, update_self]
    by_cases b : i = j
    · subst b; rw [update_self, update_self, e]
    · rw [update_of_ne b, update_of_ne b, h.sent]
  · rw [update_of_ne a, update_of_ne a, h.sent]
/-- The call is no stage and no test. -/
def Other : Post R → Prop | .send _ (.stage ..) _ | .test .. => False | _ => True
/-- What a call writes into the notes. -/
def wrote (M : Notes R) : (x : Post R) → Option ((l : Label R) × l.Msg) → Notes R
  | .send j .., some y => noted M j y.1 y.2
  | _, _ => M
/-- The reply of a call that treats no tag, with the message that it notes. -/
def other (panel : p.Crew → Finset p.Party) (C C' : Finset p.Party) : (x : Post R) → Notes R → Run R (x.Reply × Option ((l : Label R) × l.Msg))
  | .fix .., _ => pure ((), none)
  | .hash z, M => (·, none) <$> (M.set z).elim (look (.hash z)) pure
  | .give j y _, _ => (fun d => (d j, none)) <$> deposit y
  | .send j (.top a msg) J, M => (fun y => (y, some ⟨.top a msg, y⟩)) <$> sample (top panel C C' M j a msg J)
  | .send j (.open a v) J, M => (fun y => (y, some ⟨.open a v, y⟩)) <$> «open» panel C C' 0 M j a v J
  | .send j (.answer a v e) J, M => do
    let ξ : p.Party → Twin R ← look (.keys a v e)
    let u ← sample (unif (Label.answer a v e).Msg)
    let y ← inner panel C C' 0 M j a v e J ξ u
    pure (← cover J.crew (ξ j) j (.answer a v e) y, some ⟨.answer a v e, y⟩)
  | x, _ => pure (x.refuse, none)
theorem mid_other (τ : ℕ) {x : Post R} (hx : Other x) (B : Board R) : mid panel C C' τ 0 (.inr x) B =
    if B.1.Allows panel C B.2.1.who x then (fun r => (r.1, B.1.note x r.1, wrote B.2.1 x r.2, B.2.2)) <$> other panel C C' x B.2.1
    else pure (x.refuse, B) := by
  obtain ⟨B, M, kept⟩ := B
  rcases x with _ | z | ⟨j, l, J⟩ | _ | _
  · rfl
  · simp only [mid, side, other, Functor.map_map, wrote]
  · cases l with
    | stage => exact hx.elim
    | top => simp only [mid, side, other, Functor.map_map, wrote]
    | «open» => simp only [mid, side, other, Functor.map_map, wrote]
    | answer => simp only [mid, side, other, answer, Nat.zero_le, if_true, map_bind, map_pure, wrote]
  · simp only [mid, side, other, Functor.map_map, wrote]
  · exact hx.elim
theorem reads_other (x : Post R) (M : Notes R) : Reads Quiet (other panel C C' x M) := by
  rcases x with _ | z | ⟨j, l, J⟩ | _ | _
  · trivial
  · refine Reads.map _ ?_
    rcases M.set z with _ | y
    exacts [reads_look (by simp), trivial]
  · cases l with
    | stage => trivial
    | top => exact (Reads.sample _).map _
    | «open» =>
      exact Reads.map _ ((Reads.sample _).bind fun _ => Reads.ite ((reads_sums J).bind fun _ => (reads_look (by simp)).bind fun _ =>
        (reads_look (by simp)).bind fun _ => trivial) trivial)
    | answer =>
      refine (reads_look (by simp)).bind fun _ => (Reads.sample _).bind fun _ => Reads.bind ?_ fun _ => (reads_cover ..).bind fun _ => trivial
      refine Reads.ite ((reads_sums J).bind fun _ => ?_) trivial
      rw [if_pos rfl]
      exact (reads_look (by simp)).bind fun _ => trivial
  · exact ((reads_look (by simp)).map _).map _
  · trivial
theorem other_near {M M' : Notes R} (h : Near M M') (x : Post R) : other panel C C' x M = other panel C C' x M' := by
  rcases x with _ | z | ⟨j, l, J⟩ | _ | _
  · rfl
  · simp only [other, h.set]
  · cases l with
    | stage => rfl
    | top a msg =>
      have e : M.sent (.top a msg) = M'.sent (.top a msg) := funext (h.sent (.top a msg))
      simp only [other, top, rest, h.who, e]
    | «open» a v =>
      have e : M.sent (.open a v) = M'.sent (.open a v) := funext (h.sent (.open a v))
      simp only [other, «open», Done, rest, h.who, e]
    | answer a v e' =>
      have e : M.sent (.answer a v e') = M'.sent (.answer a v e') := funext (h.sent (.answer a v e'))
      simp only [other, inner, Done, rest, h.who, e, if_true]
  · rfl
  · rfl
/-- What such a call notes lies under its own label. -/
def Fit : (x : Post R) → Option ((l : Label R) × l.Msg) → Prop
  | .send _ l _, y => ∃ m, y = some ⟨l, m⟩
  | _, _ => True
theorem other_fit {x : Post R} (hx : Other x) (M : Notes R) (T : Tab (V R)) :
    ∀ r ∈ (lawWith (ro (ν R)) (other panel C C' x M) T).support, Fit x r.1.2 := by
  intro r hr
  rcases x with _ | z | ⟨j, l, J⟩ | _ | _
  · trivial
  · trivial
  · cases l with
    | stage => exact hx.elim
    | top => rw [other, lawWith_map, PMF.mem_support_map_iff] at hr; obtain ⟨_, -, rfl⟩ := hr; exact ⟨_, rfl⟩
    | «open» => rw [other, lawWith_map, PMF.mem_support_map_iff] at hr; obtain ⟨_, -, rfl⟩ := hr; exact ⟨_, rfl⟩
    | answer =>
      simp only [other, mem_lawWith_seq, mem_lawWith_pure] at hr
      obtain ⟨_, -, _, -, _, -, _, -, rfl⟩ := hr; exact ⟨_, rfl⟩
  · trivial
  · trivial

/-! ## The record -/
/-- Who has sent, after a call. -/
def whoAfter (who : Label R → Finset p.Party) : Post R → Label R → Finset p.Party
  | .send j l _ => update who l (insert j (who l))
  | _ => who
theorem wrote_who {M : Notes R} {x : Post R} {y} (h : Fit x y) : (wrote M x y).who = whoAfter M.who x := by
  rcases x with _ | z | ⟨j, l, J⟩ | _ | _
  case send => obtain ⟨m, rfl⟩ := h; rfl
  all_goals rfl
structure Sound (C : Finset p.Party) (B : Record R) (who : Label R → Finset p.Party) : Prop where
  fixed : ∀ l J, B.jobs l = some J → B.fixed l.attempt = some J.fixed
  last : ∀ a j v, B.last a j = some v → j ∈ who (.stage a p.last v)
  sent : ∀ l j, j ∈ who l → ∃ J, B.jobs l = some J ∧ j ∈ crowd C J
theorem note_jobs (B : Record R) (j l J r) : (B.note (.send j l J) r).jobs = update B.jobs l (some J) := by
  cases l <;> simp only [Record.note] <;> first | rfl | (split_ifs <;> rfl)
theorem note_fixed (B : Record R) (j l J r) : (B.note (.send j l J) r).fixed = B.fixed := by
  cases l <;> simp only [Record.note] <;> first | rfl | (split_ifs <;> rfl)
theorem note_last (B : Record R) (j l J r) : (B.note (.send j l J) r).last = match l with
    | .stage a s v => if s = p.last then update B.last a (update (B.last a) j (some v)) else B.last
    | _ => B.last := by
  cases l <;> simp only [Record.note] <;> first | rfl | (split_ifs <;> rfl)
theorem Sound.note {B : Record R} {who} (h : Sound C B who) {x : Post R} (ok : B.Allows panel C who x) (r : x.Reply) :
    Sound C (B.note x r) (whoAfter who x) := by
  rcases x with ⟨a, y⟩ | z | ⟨j, l, J⟩ | _ | _
  · refine ⟨fun l J e => ?_, h.last, h.sent⟩
    have := h.fixed l J e
    show update B.fixed a (some y) l.attempt = _
    rw [update_of_ne (by rintro rfl; rw [show B.fixed l.attempt = none from ok] at this; cases this), this]
  · exact h
  · have sub (l') : who l' ⊆ update who l (insert j (who l)) l' := by
      by_cases e : l' = l
      · subst e; rw [update_self]; exact subset_insert _ _
      · rw [update_of_ne e]
    refine ⟨fun l' J' e => ?_, fun a i v e => ?_, fun l' i e => ?_⟩
    · rw [note_jobs] at e; rw [note_fixed]
      by_cases k : l' = l
      · subst k; rw [update_self] at e; cases e; exact ok.2.2.1
      · rw [update_of_ne k] at e; exact h.fixed l' J' e
    · rw [note_last] at e
      show i ∈ update who l (insert j (who l)) _
      cases l with
      | stage a' s v' =>
        dsimp only at e
        split_ifs at e with k
        · subst k
          by_cases k₁ : a = a'
          · subst k₁
            rw [update_self] at e
            by_cases k₂ : i = j
            · subst k₂; rw [update_self] at e; cases e; rw [update_self]; exact mem_insert_self _ _
            · rw [update_of_ne k₂] at e; exact sub _ (h.last _ _ _ e)
          · rw [update_of_ne k₁] at e; exact sub _ (h.last _ _ _ e)
        · exact sub _ (h.last _ _ _ e)
      | _ => exact sub _ (h.last _ _ _ e)
    · rw [note_jobs]
      change i ∈ update who l (insert j (who l)) l' at e
      by_cases k : l' = l
      · subst k
        rw [update_self] at e ⊢
        refine ⟨J, rfl, ?_⟩
        rcases mem_insert.1 e with rfl | e
        · exact ok.1
        · obtain ⟨J', a, b⟩ := h.sent _ _ e
          rcases ok.2.2.2.1 with z | z <;> rw [z] at a <;> cases a
          exact b
      · rw [update_of_ne k] at e ⊢; exact h.sent _ _ e
  · exact ⟨h.fixed, h.last, h.sent⟩
  · exact ⟨h.fixed, h.last, h.sent⟩
theorem sound_start : Sound C ({} : Record R) (fun _ => ∅) := ⟨nofun, nofun, fun _ _ e => absurd e (notMem_empty _)⟩

/-- All honest signers have sent under the last stage on this view. -/
def Full (C : Finset p.Party) (B : Record R) (who : Label R → Finset p.Party) (a : Name) (v : View) : Prop :=
  ∃ J, B.jobs (.stage a p.last v) = some J ∧ crowd C J ⊆ who (.stage a p.last v)
theorem Full.note {B : Record R} {who a v} (h : Full C B who a v) {x : Post R} (ok : B.Allows panel C who x) (r : x.Reply) :
    Full C (B.note x r) (whoAfter who x) a v := by
  rcases x with _ | _ | ⟨j, l, J⟩ | _ | _
  case send =>
    obtain ⟨J', e, s⟩ := h
    have ne : Label.stage a p.last v ≠ l := by
      rintro rfl
      rcases ok.2.2.2.1 with z | z <;> rw [z] at e <;> cases e
      exact ok.2.1 (s ok.1)
    exact ⟨J', by rw [note_jobs, update_of_ne ne, e], by rwa [whoAfter, update_of_ne ne]⟩
  all_goals exact h

/-! ## Stages and tests -/
theorem mid_stage (τ ϑ : ℕ) (j a s v J) (B : Board R) : mid panel C C' τ ϑ (.inr (.send j (.stage a s v) J)) B =
    if B.1.Allows panel C B.2.1.who (.send j (.stage a s v) J) then (fun y => ((Label.stage a s v).shown j y,
      B.1.note (.send j (.stage a s v) J) ((Label.stage a s v).shown j y), noted B.2.1 j _ y, keep B.2.2 j (.stage a s v) y)) <$>
        stage panel C C' τ B.2.1 j a s v J else pure (0, B) := by
  obtain ⟨B, M, kept⟩ := B
  simp only [mid, side, Functor.map_map]; rfl
theorem mid_test (τ ϑ : ℕ) (a j v reply) (B : Board R) : mid panel C C' τ ϑ (.inr (.test a j v reply)) B =
    if B.1.Allows panel C B.2.1.who (.test a j v reply) then (fun y => (y, B.1.note (.test a j v reply) y, B.2)) <$>
      test panel C C' τ B a j v reply else pure (False, B) := by
  simp only [mid, side, Functor.map_map]; rfl
theorem mid_hash (τ ϑ : ℕ) (z) (B : Board R) : mid panel C C' τ ϑ (.inl z) B = (·, B) <$> call (R := V R) (.inl (.inl z)) := rfl
theorem quiet_hash (z : Bytes) : Reads Quiet (call (R := V R) (.inl (.inl z))) := Reads.call ⟨nofun, nofun⟩
theorem cases_post (x : Post R) : Other x ∨ (∃ j a s v J, x = .send j (.stage a s v) J) ∨ ∃ a j v r, x = .test a j v r := by
  rcases x with _ | z | ⟨j, l, J⟩ | _ | _
  · exact .inl trivial
  · exact .inl trivial
  · cases l with
    | stage => exact .inr (.inl ⟨_, _, _, _, _, rfl⟩)
    | _ => exact .inl trivial
  · exact .inl trivial
  · exact .inr (.inr ⟨_, _, _, _, rfl⟩)

end MoulinCores.Wire.First.Mid.Tagged
