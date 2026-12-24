import Sylvanite.Spec.Math.Passwords.LinHarden
import Sylvanite.Proof.Math.Passwords.BridgeOk
import Sylvanite.Proof.Math.Passwords.Thief
/-! The hardening games use each session once. -/
namespace Sylvanite.Pw.Harden
open Final
variable {K S St SK K' St' SK' : Type} {F : Maps K St SK K' St' SK'} (shape : Bytes → Option Shape)

def Web.map (f : K → K') (w : Web K) : Web K' :=
  ⟨w.tenant, Prod.map id f w.key, w.older.map (Prod.map id f), w.stretch, w.decoy⟩
abbrev Waiting.held (p : Waiting St) : List St := p.states.map Prod.fst

theorem nat_serve (keys seen rates tenant msg now full q) : NatP F id (serve shape keys seen rates tenant msg now full q)
    (serve shape (keys.map (Prod.map id F.sk)) seen rates tenant msg now full q) :=
  .bind_id (.lift _) fun _ => .bind_id (.lift _) fun _ => .evaluate _ _ _ _ _ _ fun _ _ _ => .spend ..
theorem tr_serve (keys seen rates tenant msg now full q) :
    CalmP (serve shape keys seen rates tenant msg now full q : Party K (S × ℕ) SK _) :=
  .calm_bind (.lift _) fun _ => .calm_bind (.lift _) fun _ => .evaluate _ _ _ _ _ _ fun _ _ _ => .spend ..

theorem nat_start (w a x r n) : NatP F (Prod.map id (Waiting.map F.st)) (start shape w a x r n)
    (start shape (w.map F.k) a x r n) :=
  .bind (.need F.k _ (NatP.lookup_map F.k (w.key :: w.older) _)) fun _ => .bind_id (.lift _) fun _ =>
    .bind_id (.lift _) fun _ => .bind (.mapM_same _ fun _ => .ask ..) fun _ => .pure' (by
      simp [Waiting.map, Function.comp_def])
theorem tr_start (w a x r n) : TrP [] (start shape w a x r n : Party K (S × ℕ) SK _) fun o => o.2.held :=
  .calm_bind (.need ..) fun _ => .calm_bind (.lift _) fun _ => .calm_bind (.lift _) fun _ =>
    .bind [] (.new_mapM _ fun _ => .ask ..) (.refl _) fun _ => .pure' (by
      simp [Waiting.held, Function.comp_def, ← List.map_eq_flatMap, List.Subperm.refl])

abbrev m3 {β} (g : St → St') : Bytes × Waiting St × β → Bytes × Waiting St' × β := Prod.map id (Prod.map (Waiting.map g) id)

theorem nat_enrol (w a pw keep) : NatP F (m3 F.st) (enrol shape w a pw keep) (enrol shape (w.map F.k) a pw keep) :=
  .bind_id (.elim_id _ (.rand _) fun _ => .pure' rfl) fun _ => .bind_id (.rand _) fun _ =>
    .bind_id (.enrolment ..) fun _ => .bind_id (.input _) fun _ => .bind (nat_start ..) fun _ => .pure' rfl
theorem tr_enrol (w a pw keep) : TrP [] (enrol shape w a pw keep : Party K (S × ℕ) SK _) fun o => o.2.1.held :=
  .calm_bind (.elim _ (.rand _) fun _ => .calm_pure _) fun _ => .calm_bind (.rand _) fun _ =>
    .calm_bind (.enrolment ..) fun _ => .calm_bind (.input _) fun _ => .bind [] (tr_start ..) (.refl _) fun _ =>
      .pure' (by simp [List.Subperm.refl])
theorem nat_rekey (w o) : NatP F (m3 F.st) (rekey shape w o) (rekey shape (w.map F.k) o) :=
  .bind_id (.enrolment ..) fun _ => .bind_id (.need_id ..) fun _ => .bind (nat_start ..) fun _ => .pure' rfl
theorem tr_rekey (w o) : TrP [] (rekey shape w o : Party K (S × ℕ) SK _) fun o => o.2.1.held :=
  .calm_bind (.enrolment ..) fun _ => .calm_bind (.need ..) fun _ => .bind [] (tr_start ..) (.refl _) fun _ =>
    .pure' (by simp [List.Subperm.refl])
theorem nat_verify (w a pw r) : NatP F (m3 F.st) (verify shape w a pw r) (verify shape (w.map F.k) a pw r) :=
  .bind_id (.hash ..) fun _ => .bind_id (.elim_id _ (.pure' rfl) fun _ => .lift _) fun _ =>
    .bind_id (.input _) fun _ => .bind (nat_start ..) fun _ => .pure' rfl
theorem tr_verify (w a pw r) : TrP [] (verify shape w a pw r : Party K (S × ℕ) SK _) fun o => o.2.1.held :=
  .calm_bind (.hash ..) fun _ => .calm_bind (.elim _ (.calm_pure _) fun _ => .lift _) fun _ =>
    .calm_bind (.input _) fun _ => .bind [] (tr_start ..) (.refl _) fun _ => .pure' (by simp [List.Subperm.refl])
theorem nat_rw (p : Waiting St) (r) : NatP F id (p.rw r) ((p.map F.st).rw r) := .bind_id (.agree ..) fun _ => .rw ..
theorem tr_rw (p : Waiting (S × ℕ)) (r) : TrP p.held (p.rw r : Party K _ SK _) fun _ => [] :=
  .use_bind (.agree ..) fun _ => .rw ..
theorem nat_enrolled (p : Waiting St) (s r) : NatP F id (enrolled p s r) (enrolled (p.map F.st) s r) :=
  .bind_id (nat_rw ..) fun _ => .bind_id (.enclose ..) fun _ => .lift _
theorem tr_enrolled (p : Waiting (S × ℕ)) (s r) : TrP p.held (enrolled p s r : Party K _ SK _) fun _ => [] :=
  .use_bind (tr_rw ..) fun _ => .calm_bind (.enclose ..) fun _ => .lift _
theorem nat_verified (p : Waiting St) (s r) : NatP F id (verified p s r) (verified (p.map F.st) s r) :=
  .bind_id (nat_rw ..) fun _ => .bind_id (.disclose ..) fun _ => .pure' rfl
theorem tr_verified (p : Waiting (S × ℕ)) (s r) : TrP p.held (verified p s r : Party K _ SK _) fun _ => [] :=
  .use_bind (tr_rw ..) fun _ => .calm_bind (.disclose ..) fun _ => .calm_pure _

theorem filterMap_get {α β} (f : α → β) (l : List α) (is : List ℕ) :
    is.filterMap ((l.map f)[·]?) = (is.filterMap (l[·]?)).map f := by
  simp [List.map_filterMap]

theorem nat_web (c : Cfg) (keys) : NatP F (Web.map F.k) (c.web keys) (c.web (keys.map (Prod.map id F.k))) :=
  .bind_id (.check ..) fun _ => .bind (.need (Prod.map id F.k) _ List.getElem?_map) fun _ =>
    .pure' (by rw [filterMap_get]; rfl)
theorem tr_web (c : Cfg) (keys) : CalmP (c.web keys : Party K (S × ℕ) SK _) :=
  .calm_bind (.check ..) fun _ => .calm_bind (.need ..) fun _ => .calm_pure _

/-! ### The malicious service -/

def Job.map (g : St → St') (j : Job St) : Job St' := ⟨j.p.map g, j.pw, j.kind⟩
def Shop.map (f : K → K') (g : St → St') (s : Shop K St) : Shop K' St' :=
  { s with keys := s.keys.map (Prod.map id f), jobs := s.jobs.map (Option.map (Job.map g)) }
def Shop.held (s : Shop K St) : List St := s.jobs.flatMap fun j => j.elim [] (·.p.held)

theorem flatMap_set {α β} (f : α → List β) (l : List α) {j a} (h : l[j]? = some a) (b) :
    (f a ++ (l.set j b).flatMap f).Perm (f b ++ l.flatMap f) := by
  induction l generalizing j with
  | nil => simp at h
  | cons x l ih =>
    cases j with
    | zero => cases h; simp only [List.set_cons_zero, List.flatMap_cons]; exact List.perm_append_comm_assoc ..
    | succ j =>
      simp only [List.set_cons_succ, List.flatMap_cons]
      exact (List.perm_append_comm_assoc ..).trans (((ih h).append_left _).trans (List.perm_append_comm_assoc ..))

theorem nat_begin (s : Shop K St) (c) {first first'}
    (h : ∀ w, NatP F (Prod.map id (Job.map F.st)) (first w) (first' (w.map F.k))) :
    Nat' F (Prod.map id (Shop.map F.k F.st)) (s.begin c first) ((s.map F.k F.st).begin c first') :=
  (Nat'.run ((nat_web c _).bind h)).map fun o => by cases o <;> simp [Shop.map, Except.map, Except.toOption]
theorem tr_begin (s : Shop K (S × ℕ)) (c) {first : _ → Party K _ SK _} (h : ∀ w, TrP [] (first w) fun o => o.2.p.held) :
    Tr s.held (s.begin c first) fun o => o.2.held :=
  .map s.held (Tr.run (TrP.calm_bind (tr_web c _) h)) (.refl _) fun o => by
    cases o
    · simp [Shop.held, Except.toOption, orNil, List.Subperm.refl]
    · simpa [Shop.held, Except.toOption, orNil] using List.perm_append_comm.subperm

theorem nat_shop (q : Rogue) (hq : ∀ a b, q ≠ .load a b) (s : Shop K St) :
    Nat' F (Prod.map id (Shop.map F.k F.st)) (s.step shape q) ((s.map F.k F.st).step shape q) := by
  cases q
  case load => exact (hq _ _ rfl).elim
  case enrol => exact nat_begin s _ fun _ => .bind_id (.check ..) fun _ => .bind (nat_enrol ..) fun _ => .pure' rfl
  case verify => exact nat_begin s _ fun _ => .bind (nat_verify ..) fun _ => .pure' rfl
  case rekey => exact nat_begin s _ fun _ => .bind_id (.need_id ..) fun _ => .bind (nat_rekey ..) fun _ => .pure' rfl
  case finish j r =>
    have e : (s.map F.k F.st).jobs[j]?.join = s.jobs[j]?.join.map (Job.map F.st) := by
      simp only [Shop.map, List.getElem?_map]; rcases s.jobs[j]? with _ | _ | _ <;> rfl
    simp only [Shop.step, e]
    rcases s.jobs[j]?.join with _ | ⟨p, pw, _ | ⟨_, _⟩⟩
    · exact .pure' rfl
    · exact (Nat'.run_id (nat_enrolled ..)).map fun _ => by simp [Shop.map, List.map_set, Job.map, Waiting.map]
    · exact (Nat'.run_id (nat_verified ..)).map fun o => by
        cases o <;> simp [Shop.map, List.map_set, Job.map, Waiting.map]

theorem tr_shop (q : Rogue) (hq : ∀ a b, q ≠ .load a b) (s : Shop K (S × ℕ)) :
    Tr s.held (s.step shape q : Hon K _ SK _) fun o => o.2.held := by
  cases q
  case load => exact (hq _ _ rfl).elim
  case enrol => exact tr_begin s _ fun _ => .calm_bind (.check ..) fun _ => .bind [] (tr_enrol ..) (.refl _) fun _ => .pure' (by simp [List.Subperm.refl])
  case verify => exact tr_begin s _ fun _ => .bind [] (tr_verify ..) (.refl _) fun _ => .pure' (by simp [List.Subperm.refl])
  case rekey => exact tr_begin s _ fun _ => .calm_bind (.need ..) fun _ => .bind [] (tr_rekey ..) (.refl _) fun _ => .pure' (by simp [List.Subperm.refl])
  case finish j r =>
    simp only [Shop.step]
    rcases e : s.jobs[j]?.join with _ | ⟨p, pw, _ | ⟨_, _⟩⟩
    · exact .pure' (.refl _)
    all_goals
      have := (flatMap_set (fun j : Option (Job (S × ℕ)) => j.elim [] (·.p.held)) s.jobs
        (Option.join_eq_some_iff.1 e) none).subperm
    · exact .map _ (Tr.run (tr_enrolled ..)) this fun o => by cases o <;> exact .refl _
    · exact .map _ (Tr.run (tr_verified ..)) this fun o => by cases o <;> exact .refl _

/-- Loading a key: the shop over the longer table projects to both shops with the key appended. -/
theorem shop_load {T : Tab K S SK} (s₀ : Shop (In T.ks) (S × ℕ)) (r : Option K) (kref : Bytes) :
    ∃ s₂ : Shop (In (T.ks ++ [r])) (S × ℕ), s₂.held = s₀.held ∧
      { s₀.map (·.1.1) Prod.fst with keys := (s₀.map (·.1.1) Prod.fst).keys ++ r.toList.map (kref, ·) } =
        s₂.map (·.1.1) Prod.fst ∧
      { s₀.map (·.1.2) Prod.snd with keys := (s₀.map (·.1.2) Prod.snd).keys ++
        (r.map fun _ => T.ks.length).toList.map (kref, ·) } = s₂.map (·.1.2) Prod.snd := by
  cases r with
  | none => exact ⟨{ s₀ with keys := s₀.keys.map (Prod.map id (In.up _)) ++ [] }, rfl,
      by simp only [Shop.map, List.map_map, List.map_append]; rfl,
      by simp only [Shop.map, List.map_map, List.map_append]; rfl⟩
  | some k => exact ⟨{ s₀ with keys := s₀.keys.map (Prod.map id (In.up _)) ++ [(kref, In.new _ k)] }, rfl,
      by simp only [Shop.map, List.map_map, List.map_append]; rfl,
      by simp only [Shop.map, List.map_map, List.map_append]; rfl⟩

theorem rogue_linear (win : ∀ {K St}, Shop K St → Bool)
    (hw : ∀ {K St K' St'} (f : K → K') (g : St → St') s, win (s.map f g) = win s) : (rogue shape win).Linear := by
  let Z : Shaped (rogue shape win) := ⟨fun F s => Shop.map F.k F.st s, Shop.held⟩
  refine Z.linear (.pure ⟨{}, rfl, rfl, by simp [Z, Own, Shop.held]⟩) (fun {K S SK} q s s' T h => ?_) (fun _ _ _ => rfl)
    (fun _ _ => rfl) fun F a s => hw ..
  by_cases hq : ∀ a b, q ≠ .load a b
  · exact Z.step _ (fun F s => nat_shop shape q hq s) (fun s => tr_shop shape q hq s) h
  · simp only [not_forall, not_not] at hq
    obtain ⟨pk, kref, rfl⟩ := hq
    obtain ⟨s₀, rfl, rfl, o⟩ := h
    refine .validate _ _ fun r => ?_
    obtain ⟨s₂, e, e₁, e₂⟩ := shop_load s₀ r kref
    exact .pure ⟨by cases r <;> rfl, s₂, e₁, e₂, (congrArg (Own T.sts) e).mpr o⟩

theorem binding_linear : (binding shape).Linear := rogue_linear shape _ fun _ _ _ => rfl
theorem denying_linear : (denying shape).Linear := rogue_linear shape _ fun _ _ _ => rfl

def Back.map (f : K → K') (g : St → St') (s : Back K St) : Back K' St' := { s with shop := s.shop.map f g }

theorem tr_back {β} {q : Rogue} (hq : ∀ a b, q ≠ .load a b) (s : Shop K (S × ℕ))
    {f : q.Ans × Shop K (S × ℕ) → β × Back K (S × ℕ)} (hf : ∀ o, (f o).2.shop = o.2) :
    Tr s.held (f <$> (s.step shape q : Hon K _ SK _)) fun o => o.2.shop.held :=
  .map [] (tr_shop shape q hq s) (by simp [List.Subperm.refl]) fun _ => by simp [hf, List.Subperm.refl]

theorem oblivious_linear (b) : (oblivious shape b).Linear := by
  let Z : Shaped (oblivious shape b) := ⟨fun F s => Back.map F.k F.st s, fun s => s.shop.held⟩
  refine Z.linear (.rand _ fun d => .pure ⟨{ decoy := d }, rfl, rfl, by simp [Z, Own, Shop.held]⟩)
    (fun {K S SK} q s s' T h => ?_) (fun _ _ _ => rfl) (fun _ _ => rfl) fun F a s => rfl
  cases q
  case load pk kref =>
    obtain ⟨s₀, rfl, rfl, o⟩ := h
    refine .validate _ _ fun r => ?_
    obtain ⟨s₂, e, e₁, e₂⟩ := shop_load s₀.shop r kref
    exact .pure ⟨by cases r <;> rfl, { s₀ with shop := s₂ },
      congrArg (fun x => { Back.map (·.1.1) Prod.fst s₀ with shop := x }) e₁,
      congrArg (fun x => { Back.map (·.1.2) Prod.snd s₀ with shop := x }) e₂, (congrArg (Own T.sts) e).mpr o⟩
  case enrol =>
    exact Z.step _ (fun F s => by
        refine Nat'.ite (fun _ => .pure' rfl) fun _ => Nat'.map (nat_shop shape _ ?_ _) fun _ => rfl; simp)
      (fun s => by
        refine Tr.ite (fun _ => .pure' ?_) fun _ => tr_back shape ?_ _ fun _ => rfl; exacts [.refl _, by simp]) h
  case rekey =>
    exact Z.step _ (fun F s => by
        refine Nat'.elim_id _ (.pure' rfl) fun _ => Nat'.map (nat_shop shape _ ?_ _) fun _ => rfl; simp)
      (fun s => by
        refine Tr.elim _ (.pure' ?_) fun _ => tr_back shape ?_ _ fun _ => rfl; exacts [.refl _, by simp]) h
  case verify c t pw =>
    cases t
    case inr =>
      exact Z.step _ (fun F s => by
        refine Nat'.ite (fun _ => .pure' rfl) fun _ => Nat'.map (nat_shop shape _ ?_ _) fun _ => rfl; simp)
        (fun s => by
        refine Tr.ite (fun _ => .pure' ?_) fun _ => tr_back shape ?_ _ fun _ => rfl; exacts [.refl _, by simp]) h
    case inl i =>
      refine Z.step _ (fun F s => ?_) (fun s => ?_) h
      · change Nat' _ _ (Back.step shape b (.verify c (.inl i) pw) s) (Back.step shape b (.verify c (.inl i) pw) (s.map _ _))
        simp only [Back.step, show (s.map F.k F.st).stored = s.stored from rfl]
        split
        · refine .ite (fun _ => .pure' rfl) fun _ => Nat'.map (nat_shop shape _ ?_ _) fun _ => rfl; simp
        · exact .pure' rfl
      · change Tr _ (Back.step shape b (.verify c (.inl i) pw) s) _
        simp only [Back.step]
        split
        · refine .ite (fun _ => .pure' ?_) fun _ => tr_back shape ?_ _ fun _ => rfl; exacts [.refl _, by simp]
        · exact .pure' (.refl _)
  case finish j r =>
    refine Z.step _ (fun F s => Nat'.map (nat_shop shape (.finish j r) (by simp) _) fun o => ?_)
      (fun s => tr_back shape (q := .finish j r) (by simp) _ fun o => ?_) h
    · simp only [Z, show (Back.map F.k F.st s).jobs = s.jobs from rfl]
      rcases o with ⟨_ | _, _⟩ <;> rcases s.jobs[j]? with _ | ⟨_, _ | _⟩ <;> rfl
    · rcases o with ⟨_ | _, _⟩ <;> rcases s.jobs[j]? with _ | ⟨_, _ | _⟩ <;> rfl

end Sylvanite.Pw.Harden
