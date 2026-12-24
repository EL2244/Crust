import Common.Channels.Witness.Ground
import Common.Channels.Witness.Budget
import Common.Tools.Prog
/-! # An honest relay in the real game: every check passes

Parties 0 and 1 hold shares that sum to zero, and party 2 watches. The keys are uniform, the streams come from the PRF and
`G` is a random oracle, for any choice of primitives. A coordinator that hands on each message makes all three parties
pass. -/
noncomputable section
namespace Common.Channels.Witness
open Classical Finset Function Common.Threshold Suite
variable {ρ : Rounds ℕ} (Γ : Suite ρ) (a : ρ.At) (δ : ℕ → ρ.D)

/-- A command starts the check, and each reply moves it on. -/
def actOf (i : ℕ) : Command plainTypes ⊕ Bool → Act ρ ρ.V ρ.D
  | .inl _ => .commit a (δ i) | .inr false => .release a | .inr true => .passes a
def verdictOf : (x : Act ρ ρ.V ρ.D) → x.Ans → Prop | .release _, r | .passes _, r => r | _, _ => False
/-- One act a step, whose answer is the output. -/
def checking : Protocol plainTypes Empty (fun _ => Unit) ρ where
  In := Bool
  Out := Prop
  State := Unit
  setup := pure ((), fun _ => (), ())
  card _ i := i
  coins := .pure ()
  step i _ x _ _ := .ask (.inr (actOf a δ i x)) fun r => .ret ((verdictOf _ r, []), ())
  ideal _ _ x := x.elim
  verify _ _ _ _ := pure False
abbrev Reply := Option ((Prop × List Γ.Msg) × List (Note plainTypes))
variable {Γ}
/-- The commitment, the opening and the first tag in a party's message. -/
def comIn : Reply Γ → Γ.Com | some ((_, [.commitment c _]), _) => c | _ => (default, 0)
def rndIn : Reply Γ → Γ.Rnd | some ((_, [.opening r _]), _) => r | _ => default
def tagIn : Reply Γ → Γ.Tag
  | some ((_, [.commitment _ [t]]), _) | some ((_, [.opening _ [t]]), _) | some ((_, [.passed [t]]), _) => t | _ => default
def both {β : Type} (f : Reply Γ → β) (y₀ y₁ : Reply Γ) (j : ℕ) : β := if j = 0 then f y₀ else f y₁
variable (Γ)
/-- The coordinator lists the commitments and the openings, and hands on the tags. -/
def relay : Adversary (Real (checking a δ) Γ) Unit := fun _ =>
  .ask (.step 0 0 (.inl (.other ()))) fun c₀ => .ask (.step 1 0 (.inl (.other ()))) fun c₁ =>
  let L := both comIn c₀ c₁
  .ask (.step 0 0 (.inr (false, .commitments a L (both tagIn c₀ c₁)))) fun o₀ =>
  .ask (.step 1 0 (.inr (false, .commitments a L (both tagIn c₀ c₁)))) fun o₁ =>
  let r := both rndIn o₀ o₁
  .ask (.step 0 0 (.inr (true, .openings a r (both tagIn o₀ o₁)))) fun p₀ =>
  .ask (.step 1 0 (.inr (true, .openings a r (both tagIn o₀ o₁)))) fun p₁ =>
  .ask (.step 2 0 (.inr (true, .passed a (both tagIn p₀ p₁) [.inl (listOf a.2 L), .inr (listOf a.2 r)]))) fun _ => .ret ()
/-- The log shows a passed check at each of the parties `T`. -/
def passedAt (T : Finset ℕ) : LogGoal (checking a δ) Unit := fun _ w =>
  pure (∀ i ∈ T, ∃ n notes, Event.step i n (.inr true) True notes ∈ w.events)
def free : Model (checking a δ).onBoard := .static fun _ => 0

variable {Γ a δ}
theorem mem_code {β : Type} {i : ℕ} {bad} {p : Γ.Code β} {z r}
    (h : r ∈ results (((checking a δ).code Γ p).serve ((Real (checking a δ) Γ).link bad i) ((), z))) :
    ∃ u ∈ results (p.serve (serve Γ.keyed bad i) z), r.1 = (u.1.1, (), u.1.2) := by
  induction p generalizing z with
  | ret b => obtain rfl := mem_lawWith_pure.1 h; exact ⟨_, mem_lawWith_pure.2 rfl, rfl⟩
  | draw d k ih =>
    obtain ⟨b, hb, h⟩ := (PMF.mem_support_bind_iff ..).1 h
    obtain ⟨u, hu, e⟩ := ih b h
    exact ⟨u, (PMF.mem_support_bind_iff ..).2 ⟨b, hb, hu⟩, e⟩
  | ask y k ih =>
    obtain ⟨x, hx, h⟩ := mem_lawWith_seq.1 h
    obtain ⟨v, hv, rfl⟩ := mem_lawWith_map.1 hx
    obtain ⟨u, hu, e⟩ := ih _ h
    exact ⟨u, mem_lawWith_seq.2 ⟨v, hv, hu⟩, e⟩
/-- A step on fixed functions, from the state `l₀` to `l'` with the reply `out`. -/
def Step (f : Γ.Input → Γ.Stream) (G : ρ.Cx → ℕ → Γ.Rnd → Γ.Fp × Γ.W) (i : ℕ) (e : Γ.Proof) (y : Act ρ ρ.V ρ.D) (l₀ : Γ.Local)
    (out : Reply Γ) (l' : Γ.Local) : Prop := ∃ ok l ms, out = some ((verdictOf y (answer ok e y []).1, ms), []) ∧
  (ok, l) ∈ (fixed (answers f G) (hear i l₀ e)).support ∧
  (ms, l') ∈ (fixed (answers f G) (emitAll (emit i 0 e) (answer ok e y []).2 l)).support
/-- A step of an honest party, read on any tables that hold those after the step. -/
theorem mem_step {i : ℕ} {x} {g : Config (Real (checking a δ) Γ)} {r} (hg : ∀ j, ¬ g.log.Corrupt j)
    (hx : x.isLeft → ∀ t, ¬ g.log.Started i 0 t) (h : r ∈ results ((wired (free a δ)).answer (.step i 0 x) g)) :
    let e : Γ.Proof := x.elim (fun _ => .none) (·.2); let y := actOf a δ i (x.map id (·.1))
    (∃ o, r.1.1 = some (o, []) ∧ r.1.2.log = g.log.add (.step i 0 x o [])) ∧ (∀ j ≠ i, r.1.2.state j = g.state j) ∧
      Within g.shared.2 r.1.2.shared.2 ∧ ∀ z, Within r.1.2.shared.2 z →
        Step (streams z) (hashes z) i e y (g.state i).2 r.1.1 (r.1.2.state i).2 := by
  intro e y
  have hb : g.log.Corrupt = fun _ => False := funext fun j => eq_false (hg j)
  rw [Model.answer, if_pos ⟨hg i, trivial, hx⟩, hb] at h
  obtain ⟨c, -, h⟩ := mem_lawWith_seq.1 h
  obtain ⟨s, hs, h⟩ := mem_lawWith_seq.1 h
  obtain rfl := mem_lawWith_pure.1 h
  erw [serve_seq] at hs
  obtain ⟨s₁, h₁, hs⟩ := mem_lawWith_seq.1 hs
  obtain ⟨u₁, k₁, e₁⟩ := mem_code h₁
  obtain ⟨⟨_, _⟩, _⟩ := s₁
  cases e₁
  have hs : s ∈ results ((((checking a δ).code Γ (emitAll (emit i 0 e) (answer u₁.1.1.1 e y []).2 u₁.1.1.2)) >>= fun m =>
      pure ((((verdictOf y (answer u₁.1.1.1 e y []).1, m.1), []), (), m.2))).serve
        ((Real (checking a δ) Γ).link (fun _ => False) i) ((), u₁.1.2)) := hs
  rw [serve_seq] at hs
  obtain ⟨s₂, h₂, hs⟩ := mem_lawWith_seq.1 hs
  obtain ⟨u₂, k₂, e₂⟩ := mem_code h₂
  obtain ⟨⟨_, _⟩, _⟩ := s₂
  cases e₂
  obtain rfl := mem_lawWith_pure.1 hs
  have all : ∀ (t : List (Act ρ ρ.V ρ.D)) (l : Γ.Local), Addressed i (emitAll (emit i 0 e) t l) := fun t => by
    induction t with
    | nil => exact fun _ => trivial
    | cons x t ih => exact fun l => (addressed_emit ..).bind fun _ => (ih _).bind fun _ => trivial
  obtain ⟨w₁, m₁⟩ := ground (addressed_hear ..) k₁
  obtain ⟨w₂, m₂⟩ := ground (all ..) k₂
  refine ⟨⟨_, rfl, rfl⟩, fun j c => by dsimp only; erw [@update_of_ne _ _ (_) _ _ c], w₁.trans w₂,
    fun z w => ⟨_, u₁.1.1.2, _, rfl, m₁ z (w₂.trans w), ?_⟩⟩
  dsimp only
  erw [@update_self _ _ (_)]
  exact m₂ z w

/-! ## Each step on fixed functions -/
section Fixed
variable {f : Γ.Input → Γ.Stream} {G : ρ.Cx → ℕ → Γ.Rnd → Γ.Fp × Γ.W} {i : ℕ} {l l' : Γ.Local} {ok : Prop} {ms : List Γ.Msg}
  {L : ℕ → Γ.Com} {r : ℕ → Γ.Rnd} {tags : ℕ → Γ.Tag}
theorem tagged_of {lab v} (h : ∀ j ∈ v.1.2.erase i, tags j = (f (lab j, j, i, v)).2.2) :
    fixed (answers f G) (tagged i lab v tags) = .pure True := by
  rw [tagged, fixed_map _ (fixed_mapM _ _ (fun j => (f (lab j, j, i, v)).2.2) (fun _ => rfl) _)]
  exact congrArg _ (eq_true (List.map_congr_left fun j hj => (h j ((mem_sort _).1 hj)).symm))
theorem tagsTo_eq (lab v T) : fixed (answers f G) (tagsTo i lab v T) = .pure (listOf (T.erase i) fun j => (f (lab, i, j, v)).2.2) :=
  fixed_mapM _ _ _ (fun _ => rfl) _
theorem mem_one {e x} (h : (ms, l') ∈ (fixed (answers f G) (emitAll (emit i 0 e) [x] l)).support) :
    ∃ m, ms = [m] ∧ (m, l') ∈ (fixed (answers f G) (emit i 0 e l x)).support := by
  rw [emitAll, fixed_bind] at h
  obtain ⟨y, hy, h⟩ := (PMF.mem_support_bind_iff ..).1 h
  cases (PMF.mem_support_pure_iff ..).1 h
  exact ⟨_, rfl, hy⟩
theorem at_start (hi : ρ.Member i a) (h : (ok, l) ∈ (fixed (answers f G) (hear i (.init Γ) .none)).support)
    (h' : (ms, l') ∈ (fixed (answers f G) (emitAll (emit i 0 .none) [.commit a (δ i)] l)).support) :
    ∃ u, let c := com f G a δ (fun _ => u) i
      ms = [.commitment c (listOf (a.2.erase i) fun j => (f (.commitment c, i, j, a, [])).2.2)] ∧
        l'.own a = some ([], c, u) ∧ l'.got a = none ∧ ¬ l'.dead a := by
  cases (PMF.mem_support_pure_iff ..).1 h
  replace h' := mem_one h'
  obtain ⟨m, rfl, h'⟩ := h'
  rw [commits f G a 0 δ i hi] at h'
  obtain ⟨u, -, h'⟩ := (PMF.mem_support_bind_iff ..).1 h'
  cases (PMF.mem_support_pure_iff ..).1 h'
  exact ⟨u, rfl, update_self .., rfl, id⟩
theorem at_release {l₀ : Γ.Local} (o : l₀.own a = some ([], L i, r i)) (g : l₀.got a = none) (d : ¬ l₀.dead a)
    (ht : ∀ j ∈ a.2.erase i, tags j = (f (.commitment (L j), j, i, a, [])).2.2)
    (h : (ok, l) ∈ (fixed (answers f G) (hear i l₀ (.commitments a L tags))).support)
    (h' : (ms, l') ∈ (fixed (answers f G) (emitAll (emit i 0 (.commitments a L tags))
      (answer ok (.commitments a L tags) (.release a) []).2 l)).support) :
    ms = [.opening (r i) (listOf (a.2.erase i) fun j => (f (.opening (r i), i, j, a, [.inl (listOf a.2 L)])).2.2)] ∧
      l'.own a = some ([], L i, r i) ∧ l'.got a = some L ∧ ¬ l'.dead a := by
  rw [hear, o] at h
  dsimp only at h
  rw [if_neg (by simp [d, g]), fixed_bind, tagged_of ht, PMF.pure_bind] at h
  cases (PMF.mem_support_pure_iff ..).1 h
  rw [answer, if_pos ⟨⟨trivial, rfl⟩, rfl, List.not_mem_nil⟩] at h'
  replace h' := mem_one h'
  obtain ⟨m, rfl, h'⟩ := h'
  simp only [emit, o] at h'
  rw [fixed_map _ (tagsTo_eq ..)] at h'
  cases (PMF.mem_support_pure_iff ..).1 h'
  simp [Local.after, o, d]
theorem at_pass {l₀ : Γ.Local} (hi : ρ.Member i a) (o : l₀.own a = some ([], L i, r i)) (g : l₀.got a = some L) (d : ¬ l₀.dead a)
    (hL : ∀ j ∈ a.2, L j = com f G a δ r j) (hδ : ∑ j ∈ a.2, δ j = 0)
    (ht : ∀ j ∈ a.2.erase i, tags j = (f (.opening (r j), j, i, a, [.inl (listOf a.2 L)])).2.2)
    (h : (ok, l) ∈ (fixed (answers f G) (hear i l₀ (.openings a r tags))).support)
    (h' : (ms, l') ∈ (fixed (answers f G) (emitAll (emit i 0 (.openings a r tags))
      (answer ok (.openings a r tags) (.passes a) []).2 l)).support) : ok ∧ ms = [.passed (listOf ((ρ.watchers a.1).erase i)
        fun j => (f (.passed, i, j, a, [.inl (listOf a.2 L), .inr (listOf a.2 r)])).2.2)] := by
  have b (l : Γ.Local) (o : l.own a = some ([], L i, r i)) (g : l.got a = some L) : l.basis i a r = some ([], L) := by
    rw [Local.basis, if_neg (Nat.not_lt.2 (by convert hi.2))]; simp [o, g]
  have opens : ∀ t : List ℕ, (∀ j ∈ t, j ∈ a.2) → fixed (answers f G) (t.mapM fun j => opened a j (L j) (r j)) =
      .pure (t.map fun j => some (δ j + pad f (·.2.1) .check (a, []) a.2 j)) := fun t ht => by
    induction t with
    | nil => rfl
    | cons j t ih =>
      rw [List.mapM_cons, fixed_bind, show fixed _ (opened a j (L j) (r j)) = .pure (some (δ j + pad f (·.2.1) .check (a, []) a.2 j)) by
        show PMF.pure _ = _
        simp [answers, hL j (ht j (.head _)), com, Γ.dec_enc], PMF.pure_bind, fixed_bind, ih fun k hk => ht k (.tail _ hk),
        PMF.pure_bind]
      rfl
  rw [hear, b l₀ o g] at h
  dsimp only at h
  rw [if_neg d, fixed_bind, List.nil_append, tagged_of ht, PMF.pure_bind, fixed_bind, opens _ fun j hj => (mem_sort _).1 hj,
    PMF.pure_bind] at h
  obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 ((PMF.mem_support_pure_iff ..).1 h)
  dsimp only at e₁ e₂
  have yes : ok := by
    rw [e₁]
    simp only [true_and, List.map_map, comp_def, Option.getD_some, sum_sort, sum_add_distrib, pads_cancel, add_zero, hδ]
    simp
  rw [answer, if_pos ⟨yes, rfl⟩] at h'
  replace h' := mem_one h'
  obtain ⟨m, rfl, h'⟩ := h'
  simp only [emit, if_pos hi.1, Local.after, b l (e₂ ▸ o) (e₂ ▸ g), update_self, List.nil_append] at h'
  rw [fixed_map _ (tagsTo_eq ..)] at h'
  cases (PMF.mem_support_pure_iff ..).1 h'
  exact ⟨yes, rfl⟩
theorem at_watch {past} (hi : i ∉ a.2) (hw : i ∈ ρ.watchers a.1) (hN : #(a.2 ∪ ρ.watchers a.1) ≤ ρ.N)
    (ht : ∀ j ∈ a.2.erase i, tags j = (f (.passed, j, i, a, past)).2.2)
    (h : (ok, l) ∈ (fixed (answers f G) (hear i (.init Γ) (.passed a tags past))).support) : ok := by
  rw [hear, if_neg (by simp [hi, hw, hN, Local.init]), fixed_map _ (tagged_of ht)] at h
  cases (PMF.mem_support_pure_iff ..).1 h
  trivial
variable {j : ℕ} {out : Reply Γ} {l₀ : Γ.Local}
theorem Step.start (hi : ρ.Member i a) (e : a.2.erase i = {j}) (h : Step f G i .none (.commit a (δ i)) (.init Γ) out l') :
    ∃ u, comIn out = com f G a δ (fun _ => u) i ∧ tagIn out = (f (.commitment (comIn out), i, j, a, [])).2.2 ∧
      l'.own a = some ([], comIn out, u) ∧ l'.got a = none ∧ ¬ l'.dead a := by
  obtain ⟨_, _, _, rfl, h, h'⟩ := h
  obtain ⟨u, rfl, k⟩ := at_start hi h h'
  simp only [e, listOf, sort_singleton, List.map]
  exact ⟨u, rfl, rfl, k⟩
theorem Step.release (e : a.2.erase i = {j}) (o : l₀.own a = some ([], L i, r i)) (g : l₀.got a = none) (d : ¬ l₀.dead a)
    (ht : tags j = (f (.commitment (L j), j, i, a, [])).2.2) (h : Step f G i (.commitments a L tags) (.release a) l₀ out l') :
    rndIn out = r i ∧ tagIn out = (f (.opening (r i), i, j, a, [.inl (listOf a.2 L)])).2.2 ∧
      l'.own a = some ([], L i, r i) ∧ l'.got a = some L ∧ ¬ l'.dead a := by
  obtain ⟨_, _, _, rfl, h, h'⟩ := h
  obtain ⟨rfl, k⟩ := at_release o g d (by simpa [e] using ht) h h'
  rw [e, listOf, sort_singleton]
  exact ⟨rfl, rfl, k⟩
theorem Step.pass {k} (hi : ρ.Member i a) (e : a.2.erase i = {j}) (e' : (ρ.watchers a.1).erase i = {k})
    (o : l₀.own a = some ([], L i, r i)) (g : l₀.got a = some L) (d : ¬ l₀.dead a) (hL : ∀ j ∈ a.2, L j = com f G a δ r j)
    (hδ : ∑ j ∈ a.2, δ j = 0) (ht : tags j = (f (.opening (r j), j, i, a, [.inl (listOf a.2 L)])).2.2)
    (h : Step f G i (.openings a r tags) (.passes a) l₀ out l') : (∃ ms, out = some ((True, ms), [])) ∧
      tagIn out = (f (.passed, i, k, a, [.inl (listOf a.2 L), .inr (listOf a.2 r)])).2.2 := by
  obtain ⟨_, _, _, rfl, h, h'⟩ := h
  obtain ⟨ok, rfl⟩ := at_pass hi o g d hL hδ (by simpa [e] using ht) h h'
  rw [e', listOf, sort_singleton, answer, if_pos ⟨ok, rfl⟩]
  exact ⟨⟨_, rfl⟩, rfl⟩
/-- The seven steps of the relay. -/
theorem relayed (hS : a.2 = {0, 1}) (hW : ρ.watchers a.1 = {2}) (hN : 3 ≤ ρ.N) (hδ : δ 0 + δ 1 = 0) {c₀ c₁ o₀ o₁ p₀ p₁ q : Reply Γ}
    {l₀ l₁ l₀' l₁' l₀'' l₁'' l₂ : Γ.Local} (f₁ : Step f G 0 .none (.commit a (δ 0)) (.init Γ) c₀ l₀)
    (f₂ : Step f G 1 .none (.commit a (δ 1)) (.init Γ) c₁ l₁)
    (f₃ : Step f G 0 (.commitments a (both comIn c₀ c₁) (both tagIn c₀ c₁)) (.release a) l₀ o₀ l₀')
    (f₄ : Step f G 1 (.commitments a (both comIn c₀ c₁) (both tagIn c₀ c₁)) (.release a) l₁ o₁ l₁')
    (f₅ : Step f G 0 (.openings a (both rndIn o₀ o₁) (both tagIn o₀ o₁)) (.passes a) l₀' p₀ l₀'')
    (f₆ : Step f G 1 (.openings a (both rndIn o₀ o₁) (both tagIn o₀ o₁)) (.passes a) l₁' p₁ l₁'')
    (f₇ : Step f G 2 (.passed a (both tagIn p₀ p₁) [.inl (listOf a.2 (both comIn c₀ c₁)), .inr (listOf a.2 (both rndIn o₀ o₁))])
      (.passes a) (.init Γ) q l₂) : ∀ y ∈ [p₀, p₁, q], ∃ ms, y = some ((True, ms), []) := by
  have size : #(a.2 ∪ ρ.watchers a.1) ≤ ρ.N := by rw [hS, hW]; exact le_trans (by decide) hN
  have mem (i) (hi : i ∈ a.2) : ρ.Member i a := ⟨hi, by convert size⟩
  have m₀ := mem 0 (by simp [hS]); have m₁ := mem 1 (by simp [hS])
  have e₀ : a.2.erase 0 = {1} := by rw [hS]; decide
  have e₁ : a.2.erase 1 = {0} := by rw [hS]; decide
  have w (i) (hi : i ≠ 2) : (ρ.watchers a.1).erase i = {2} := by rw [hW, erase_eq_of_notMem (by simpa using hi)]
  obtain ⟨u₀, k₀, t₀, a₀, n₀, d₀⟩ := Step.start m₀ e₀ f₁
  obtain ⟨u₁, k₁, t₁, a₁, n₁, d₁⟩ := Step.start m₁ e₁ f₂
  obtain ⟨s₀, v₀, b₀, n₀, d₀⟩ := Step.release (r := fun _ => u₀) e₀ a₀ n₀ d₀ t₁ f₃
  obtain ⟨s₁, v₁, b₁, n₁, d₁⟩ := Step.release (r := fun _ => u₁) e₁ a₁ n₁ d₁ t₀ f₄
  have hL : ∀ j ∈ a.2, both comIn c₀ c₁ j = com f G a δ (both rndIn o₀ o₁) j := by
    simp only [hS, mem_insert, mem_singleton, forall_eq_or_imp, forall_eq]
    exact ⟨k₀.trans (by rw [← s₀]; rfl), k₁.trans (by rw [← s₁]; rfl)⟩
  have hδ : ∑ j ∈ a.2, δ j = 0 := by simpa [hS] using hδ
  rw [← s₀] at b₀ v₀
  rw [← s₁] at b₁ v₁
  obtain ⟨y₀, z₀⟩ := Step.pass m₀ e₀ (w 0 (by decide)) b₀ n₀ d₀ hL hδ v₁ f₅
  obtain ⟨y₁, z₁⟩ := Step.pass m₁ e₁ (w 1 (by decide)) b₁ n₁ d₁ hL hδ v₀ f₆
  obtain ⟨_, _, _, rfl, h, -⟩ := f₇
  have ok := at_watch (by simp [hS]) (by simp [hW]) size (fun j hj => by
    rw [hS] at hj
    rcases mem_insert.1 (mem_of_mem_erase hj) with rfl | hj
    exacts [z₀, mem_singleton.1 hj ▸ z₁]) h
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨y₀, y₁, _, by rw [answer, if_pos ⟨ok, rfl⟩]; rfl⟩
end Fixed

theorem pr_one {p : Prog Empty (fun _ => Unit) Prop} (h : ∀ r ∈ results p, r.1) : Env.closed.Pr p = 1 := by
  have : mean (lawWith Env.closed.answer p ()) (fun r => ind r.1) = 1 :=
    (mean_congr _ fun r m => ind_pos (h r m)).trans (mean_const ..)
  rw [Env.pr_eq_mean]
  erw [mean_pure, this]
  rfl
theorem still {g : Log (Real (checking a δ) Γ)} {i n x o t} (h : ∀ j, ¬ g.Corrupt j) (j) : ¬ (g.add (.step i n x o t)).Corrupt j :=
  fun c => h j ((List.mem_cons.1 c).resolve_left nofun)
theorem mem_move {β : Type} {x k g r} (h : r ∈ results ((Prog.ask x k : Prog (Move (Real (checking a δ) Γ)) Move.Reply β).serve
    (wired (free a δ)).answer g)) : ∃ y ∈ results ((wired (free a δ)).answer x g),
      r ∈ results ((k y.1.1).serve (wired (free a δ)).answer y.1.2) := mem_lawWith_seq.1 h
/-- **An honest relay passes.** With probability 1 both parties of `S` and the party that watches pass the check. -/
theorem relay_passes (hS : a.2 = {0, 1}) (hW : ρ.watchers a.1 = {2}) (hN : 3 ≤ ρ.N) (hδ : δ 0 + δ 1 = 0) :
    (wired (free a δ)).adv .closed ∅ (passedAt a δ {0, 1, 2}).onWire (relay Γ a δ) = 1 := by
  refine pr_one fun w h => ?_
  obtain ⟨x, hx, h⟩ := mem_lawWith_seq.1 h
  obtain rfl := mem_lawWith_pure.1 h
  replace hx : x ∈ results ((relay Γ a δ ((), fun _ => none)).serve (wired (free a δ)).answer
      ⟨⟨(), (∅ : Finset ℕ).toList.map .corrupt⟩, fun _ => ((), .init Γ), (), .init Γ, fun _ => none⟩) := hx
  have no {p : Prop} (h : false = true) : p := nomatch h
  have c₀ : ∀ j, ¬ Log.Corrupt (S := Real (checking a δ) Γ) ⟨(), (∅ : Finset ℕ).toList.map .corrupt⟩ j := by simp [Log.Corrupt]
  obtain ⟨y₁, k, x₁⟩ := mem_move hx
  obtain ⟨⟨_, -, g₁⟩, t₁, -, f₁⟩ := mem_step c₀ (by simp [Log.Started]) k
  have c₁ : ∀ j, ¬ y₁.1.2.log.Corrupt j := by rw [g₁]; exact still c₀
  obtain ⟨y₂, k, x₂⟩ := mem_move x₁
  obtain ⟨⟨_, -, g₂⟩, t₂, w₂, f₂⟩ := mem_step c₁ (by simp [Log.Started, g₁, Log.add]) k
  have c₂ : ∀ j, ¬ y₂.1.2.log.Corrupt j := by rw [g₂]; exact still c₁
  obtain ⟨y₃, k, x₃⟩ := mem_move x₂
  obtain ⟨⟨_, -, g₃⟩, t₃, w₃, f₃⟩ := mem_step c₂ no k
  have c₃ : ∀ j, ¬ y₃.1.2.log.Corrupt j := by rw [g₃]; exact still c₂
  obtain ⟨y₄, k, x₄⟩ := mem_move x₃
  obtain ⟨⟨_, -, g₄⟩, t₄, w₄, f₄⟩ := mem_step c₃ no k
  have c₄ : ∀ j, ¬ y₄.1.2.log.Corrupt j := by rw [g₄]; exact still c₃
  obtain ⟨y₅, k, x₅⟩ := mem_move x₄
  obtain ⟨⟨p₀, r₅, g₅⟩, t₅, w₅, f₅⟩ := mem_step c₄ no k
  have c₅ : ∀ j, ¬ y₅.1.2.log.Corrupt j := by rw [g₅]; exact still c₄
  obtain ⟨y₆, k, x₆⟩ := mem_move x₅
  obtain ⟨⟨p₁, r₆, g₆⟩, t₆, w₆, f₆⟩ := mem_step c₅ no k
  have c₆ : ∀ j, ¬ y₆.1.2.log.Corrupt j := by rw [g₆]; exact still c₅
  obtain ⟨y₇, k, x₇⟩ := mem_move x₆
  obtain ⟨⟨p₂, r₇, g₇⟩, -, w₇, f₇⟩ := mem_step c₆ no k
  obtain rfl := mem_lawWith_pure.1 x₇
  have v₅ := w₆.trans w₇; have v₄ := w₅.trans v₅; have v₃ := w₄.trans v₄; have v₂ := w₃.trans v₃
  rw [t₁ 1 (by decide)] at f₂
  rw [t₂ 0 (by decide)] at f₃
  rw [t₃ 1 (by decide)] at f₄
  rw [t₄ 0 (by decide)] at f₅
  rw [t₅ 1 (by decide)] at f₆
  rw [t₆ 2 (by decide), t₅ 2 (by decide), t₄ 2 (by decide), t₃ 2 (by decide), t₂ 2 (by decide), t₁ 2 (by decide)] at f₇
  have all := relayed hS hW hN hδ (f₁ _ (w₂.trans v₂)) (f₂ _ v₂) (f₃ _ v₃) (f₄ _ v₄) (f₅ _ v₅) (f₆ _ w₇) (f₇ _ (.refl _))
  obtain ⟨_, e₀⟩ := all _ (.head _)
  obtain ⟨_, e₁⟩ := all _ (.tail _ (.head _))
  obtain ⟨_, e₂⟩ := all _ (.tail _ (.tail _ (.head _)))
  cases r₅.symm.trans e₀
  cases r₆.symm.trans e₁
  cases r₇.symm.trans e₂
  intro i hi
  refine ⟨0, [], ?_⟩
  simp only [plain, g₇, g₆, g₅, Log.add, List.map_cons, List.mem_cons]
  simp only [mem_insert, mem_singleton] at hi
  rcases hi with rfl | rfl | rfl
  exacts [.inr (.inr (.inl rfl)), .inr (.inl rfl), .inl rfl]
end Common.Channels.Witness
