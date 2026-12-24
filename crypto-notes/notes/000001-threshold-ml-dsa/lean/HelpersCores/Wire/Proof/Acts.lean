import HelpersCores.Wire.Proof.Laid
import HelpersCores.Wire.Proof.Claims
/-! # Each call on the layer fits -/
noncomputable section
namespace HelpersCores.Wire
open Classical Finset Function Common Common.KeyOnly Shape
open NunatakCores (Profile Parties Item Plan Vault Name Request View Chal onSlot)
open NunatakCores.Plain (Widths Ask Seen Safe Scene)
variable {p : Profile} {Γ : Parties} {L : Locks} {C : Cast p Γ L} {K : ℕ} {ω : Widths} {Q : ℕ} {g : Bytes → Out} {key : Key} {ε : ℝ}
  {B : Book p Γ} {D : Desk C} {u : Below p Γ L} {α : Name} {k : Fin K} {t t' : Lay C K}

variable (ω key B D u) in
/-- What the book and the desk must hold for a call on the layer. -/
def Due : Act C → Prop
  | .row r => RowOk B D u r
  | .send j l => SentOk key B D j l
  | .part (.sub α a j) _ _ => Has B D α fun X => a ∈ X.R \ C.bad ∧ j ∈ B.third α
  | .part (.mask α c a) _ _ => Real ω key B D u α ∧ Has B D α fun X => c = X.crew ∧ a ∈ X.R \ C.bad
  | .part (.stored α c a) j T => Has B D α fun X => c = X.crew ∧ a ∈ X.R \ C.bad ∧ j ∈ B.third α ∧ T = storedPoint key.pub B D α a X
  | .part (.overTop α c a) _ T => (Has B D α fun X => c = X.crew ∧ a ∈ X.R \ C.bad ∧ B.tops α (Γ.hidden c) ≠ none) ∧
      ∀ κ, rowIn ω key.pub (secrets ω key u) B D (.overTop α c a) κ = T
  | .part (.overMask α c a) _ T => (Has B D α fun X => c = X.crew ∧ a ∈ X.R \ C.bad ∧ B.tops α (Γ.hidden c) ≠ none) ∧
      ∀ κ, rowIn ω key.pub (secrets ω key u) B D (.overMask α c a) κ = T
  | .part .. => False
variable (ω k t t') in
/-- Rows stay, and so do the facts under the other keys. -/
def Beside : Prop := (∀ r, t.1.rows r ≠ none → t'.1.rows r ≠ none) ∧ ∀ k' ≠ k, ∀ key B D u, Laid ω key B D u k' t → Laid ω key B D u k' t'
theorem Beside.refl : Beside ω k t t := ⟨fun _ => id, fun _ _ _ _ _ _ => id⟩
theorem Beside.trans {t''} (h : Beside ω k t t') (h' : Beside ω k t' t'') : Beside ω k t t'' :=
  ⟨fun r e => h'.1 r (h.1 r e), fun k' e key B D u x => h'.2 k' e key B D u (h.2 k' e key B D u x)⟩
theorem Beside.rowed {k'} (h : Beside ω k t t') (x : Rowed B D k' t) : Rowed B D k' t' := fun n a r y hr ρ z => h.1 _ (x n a r y hr ρ z)
theorem Moved.beside {R M P E} (m : Moved t t' R M P E) (hR : ∀ r y, R r y → r.1 = k) (hM : ∀ l j x, M l j x → l.1 = k) (hP : ∀ r j, P r j → r.1 = k)
    (hE : ∀ r o, E r o → r.1 = k) : Beside ω k t t' := ⟨fun _ => m.row, fun _ e _ _ _ _ x => x.moved m (fun _ _ z => absurd (hR _ _ z) e)
  (fun _ _ _ z => absurd (hM _ _ _ z) e) (fun _ _ _ _ z => absurd (hP _ _ z) e) fun _ _ z => absurd (hE _ _ z) e⟩
theorem lead_key {l : Fin K × Label C} {r} (h : r ∈ (shape C K).lead l) : r.1 = l.1 := by
  obtain ⟨k, l⟩ := l
  cases l <;> simp only [shape, Option.mem_def, reduceCtorEq] at h
  · cases h; rfl
  · split_ifs at h; cases h; rfl
theorem mean_keys (okL : L.Ok ε) (o) {x x' : Value} (h : x ≠ x') (γ : L.Tag) :
    mean (unif (Keys Γ L K)) (fun κ => ind (L.tag (κ o) x - L.tag (κ o) x' = γ)) ≤ .ofReal ε := by
  refine le_trans (le_of_eq (congrArg (mean · _) ?_)) (mean_tag (O := Fin K × Γ.Party) okL o h γ)
  congr; exact Subsingleton.elim ..
theorem list_sum {ι β A : Type} [AddCommMonoid A] (R : Finset ι) (f : ι → β) (h : β → A) : ((R.toList.map f).map h).sum = ∑ a ∈ R, h (f a) := by
  rw [List.map_map, Finset.sum_map_toList]; rfl

variable (ok : C.Ok) (okΓ : Γ.Ok) (okL : L.Ok ε) (i : Fine ω Q g key B D u fun _ => False) (h : Laid ω key B D u k t) (rowed : Rowed B D k t)
include h in
theorem Laid.all {j l} (due : SentOk key B D j l) (last : Last (t.1.sent (k, l)) ((shape C K).members (k, l)) j) : ∀ n ∈ (shape C K).members (k, l), SentOk key B D n l := fun n hn => by
  by_cases e : n = j
  exacts [e ▸ due, (h.sent l n (last n (mem_erase.2 ⟨e, hn⟩))).1]
include h in
theorem Laid.sum {j l} (hj : j ∈ (shape C K).members (k, l)) (last : Last (t.1.sent (k, l)) ((shape C K).members (k, l)) j) (κ) :
    (shape C K).sum t.2 (k, l) j (fun κ => sendIn ω key.pub (secrets ω key u) B D j l fun i => κ (k, i)) κ =
      ∑ n ∈ (shape C K).members (k, l), sendIn ω key.pub (secrets ω key u) B D n l (fun i => κ (k, i)) + (((shape C K).reads (k, l)).map fun y => y.2 (t.2.rows y.1 κ)).sum := by
  rw [Shape.sum, ← add_sum_erase _ _ hj]
  exact congrArg (_ + · + _) (sum_congr rfl fun n hn => by rw [(h.sent l n (last n hn)).2])
include ok okΓ okL i h rowed
theorem fits_send {j l} (due : SentOk key B D j l) :
    (shape C K).Fits (unif _) ε t.1 t.2 (.send j (k, l) (fun κ => sendIn ω key.pub (secrets ω key u) B D j l fun i => κ (k, i)) (claim key.pub B D l)) := by
  intro hj new last
  have all := h.all due last
  have row {r κ} (e : t.1.rows (k, r) ≠ none) : t.2.rows (k, r) κ = rowIn ω key.pub (secrets ω key u) B D r fun i => κ (k, i) := by rw [(h.rows r e).2]
  have rowsum {R : Finset C.Helper} (f : C.Helper → Row C) (φ : C.U →+ C.U) (e : ∀ a ∈ R, t.1.rows (k, f a) ≠ none) (κ) : ∑ a ∈ R, φ (t.2.rows (k, f a) κ) =
      ∑ a ∈ R, φ (rowIn ω key.pub (secrets ω key u) B D (f a) fun i => κ (k, i)) := sum_congr rfl fun a ha => by rw [row (e a ha)]
  simp only [h.sum hj last]
  cases l with
  | top α c a msg =>
    refine ⟨nofun, ?_, fun κ => by simp [sendIn, shape]⟩
    rintro _ ⟨⟩
    by_contra e
    obtain ⟨o, e⟩ := Option.ne_none_iff_exists'.1 e
    obtain ⟨-, m, z⟩ := h.seeds _ o e
    obtain ⟨-, _, -, -, -, x⟩ := (h.sent _ j (z j hj)).1
    obtain ⟨-, _, -, -, -, y⟩ := due
    cases x.symm.trans y; exact z j hj new
  | own α c o =>
    obtain ⟨X, r, f⟩ := i.facts ok okΓ due.1
    have p := ok.points
    have one {M : Type} [AddCommGroup M] [Module Fq M] {a} (ha : a ∈ C.bad) (v : M) (ν) := point_named p.1 (fun a => (p.2.2.2.1 a).1) (ok.helpers.1 ha) v ν
    have two {M : Type} [AddCommGroup M] [Module L.E M] {a} (ha : a ∈ C.bad) (v : M) (ν) := point_named p.2.1 (fun a => (p.2.2.2.1 a).2) (ok.helpers.1 ha) v ν
    have three {M : Type} [AddCommGroup M] [Module Fq M] {a} (ha : a ∈ Γ.C) (v : M) (ν) := point_named p.2.2.1 p.2.2.2.2 (ok.holders.1 ha) v ν
    refine ⟨nofun, nofun, ?_⟩
    simp only [claim, f.front, Option.map_some, Option.elim_some, shape, sum_singleton, List.map_nil, List.sum_nil, add_zero, sendIn]
    cases o with
    | points | keys => simp only [one due.2, two due.2, implies_true]
    | share | sigma => simp only [three due.2, implies_true]
  | low α c A m R v b =>
    obtain ⟨X, r, f⟩ := i.facts ok okΓ due.1
    obtain ⟨-, _, e, rfl, rfl, rfl, rfl, rep, -⟩ := due
    cases f.unique e
    have sp (n) (hn : n ∈ Γ.honest r.crew) : B.replies α n = some v ∧ .block (X.plan.block b) ∈ B.spentFor α n := by
      obtain ⟨-, _, e, -, -, -, -, z⟩ := all n (f.crew ▸ hn); cases f.unique e; exact z
    have rows := (rowed.rows i f (i.whole.replied (by rw [rep]; nofun))).1
    have tr := (i.truth okΓ f fun n hn => (sp n hn).1).2.1
    have op := i.opened α r _ v id f.at ⟨f.size, f.plan ▸ .inr ⟨b, rfl⟩⟩ sp
    refine ⟨fun y hy => ?_, nofun, ?_⟩
    · simp only [shape, List.mem_append, List.mem_map, mem_toList] at hy
      rcases hy with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩
      exacts [(rows a ha).1, (rows a ha).2.1]
    simp only [claim, f.front, Option.map_some, Option.elim_some, shape, List.map_append, List.sum_append, list_sum]
    intro κ
    rw [rowsum (.xi X.plan.nonce X.crew) _ fun a ha => (rows a ha).1, rowsum (.stored α X.crew) _ fun a ha => (rows a ha).2.1]
    simp only [sendIn, rowIn, f.front, Option.elim_some, AddMonoidHom.comp_apply, ← f.R, ← f.xi, show ∀ b, onSlot (p := p) b = slotHom b from fun _ => rfl]
    simp only [← map_sum C.six, ← map_sum (slotHom b), ← map_add]
    refine congrArg _ (funext fun n => ?_)
    show onSlot b _ n = onSlot b _ n
    simp only [onSlot]
    split_ifs with z
    swap; · rfl
    have := low_sum ok okΓ X key.1.2 (f.card ok) (u.2.1.draw u.2.2 α).items.1.xi (modq key.2.1) ((u.2.1.draw u.2.2 α).xi' + 16 • X.κ.D) v.chal
    simp only [twice, map_sum, AddMonoidHom.mk'_apply, Cast.five, Cast.six, AddMonoidHom.comp_apply, AddMonoidHom.inr_apply, AddMonoidHom.inl_apply,
      AddMonoidHom.coe_fst, AddMonoidHom.coe_snd, secrets, f.secret, show key.pub.1.2 = key.1.2 from rfl]
    rw [this]
    simp only [Pi.add_apply, Pi.sub_apply, tr n (z ▸ op), view, secrets, show key.pub.2 = Common.image key.1.2 key.2 from rfl, Common.image, scale_add, smul_add,
      app_add, app_nsmul, app_scale, smul_smul]
    ring_nf
  | resp α c m R v =>
    obtain ⟨X, r, f⟩ := i.facts ok okΓ due.1
    obtain ⟨-, _, e, rfl, rfl, rfl, rep, -⟩ := due
    cases f.unique e
    have names : r.Names α.1 α.2 (.nonce X.plan.nonce) := ⟨f.size, f.plan ▸ .inl rfl⟩
    have sp (n) (hn : n ∈ Γ.honest r.crew) : B.replies α n = some v ∧ .nonce X.plan.nonce ∈ B.spentFor α n := by
      obtain ⟨-, _, e, -, -, -, z⟩ := all n (f.crew ▸ hn); exact ⟨z.1, i.spent f.at z.2 names⟩
    have rows := (rowed.rows i f (i.whole.replied (by rw [rep]; nofun))).1
    have tr := (i.truth okΓ f fun n hn => (sp n hn).1).2.2 (i.opened α r _ v id f.at names sp)
    refine ⟨fun y hy => ?_, nofun, ?_⟩
    · simp only [shape, List.mem_map, mem_toList] at hy
      obtain ⟨a, ha, rfl⟩ := hy; exact (rows a ha).1
    simp only [claim, f.front, Option.map_some, Option.elim_some, shape, list_sum]
    intro κ
    rw [sum_congr (s₁ := X.R \ C.bad) rfl fun a ha => by rw [row (rows a ha).1]]
    simp only [sendIn, rowIn, f.front, Option.elim_some, AddMonoidHom.comp_apply, ← f.R, ← f.xi]
    simp only [← map_sum C.five, ← map_add]
    refine congrArg _ ?_
    simp only [Cast.five, AddMonoidHom.comp_apply, AddMonoidHom.inr_apply, AddMonoidHom.inl_apply, AddMonoidHom.coe_fst, AddMonoidHom.coe_snd, secrets, f.secret,
      tr, view]
    exact resp_sum ok okΓ X (f.card ok) ..
  | lock α c R v w o =>
    obtain ⟨X, r, f⟩ := i.facts ok okΓ due.1
    obtain ⟨-, _, e, rfl, rfl, ho, rep, ans⟩ := due
    cases f.unique e
    have sp (n) (hn : n ∈ Γ.honest r.crew) : B.replies α n = some v ∧ B.answers α n = some w := by
      obtain ⟨-, _, e, -, -, -, z⟩ := all n (f.crew ▸ hn); exact z
    have rows := (rowed.rows i f (i.whole.replied (by rw [rep]; nofun))).2
    have tr := i.truth_all okΓ f (fun n hn => (sp n hn).1) fun y hy => i.opened α r y v id f.at hy fun n hn =>
      ⟨(sp n hn).1, i.spent f.at (i.whole.extra.answered α n (by rw [(sp n hn).2]; nofun)) hy⟩
    have total (κ : Keys Γ L K) : ∑ n ∈ Γ.honest X.crew, sendIn ω key.pub (secrets ω key u) B D n (.lock α X.crew (X.panel \ C.bad) v w o) (fun i => κ (k, i)) +
        (((shape C K).reads (k, .lock α X.crew (X.panel \ C.bad) v w o)).map fun y => y.2 (t.2.rows y.1 κ)).sum =
        C.tag (L.tag (X.lockKey (fun i => κ (k, i)) o) (value X.κ key.pub.2 v.chal (B.truth α)) - X.knownLock v.chal o -
          if o ∈ Γ.honest X.crew then L.tag (X.lockKey (fun i => κ (k, i)) o) (value X.κ key.pub.2 v.chal (v.top, w.2, w.1)) else 0) := by
      simp only [shape, list_sum]
      rw [sum_congr (s₁ := X.panel \ C.bad) rfl fun a ha => by rw [row (rows a ha o ho)]]
      simp only [sendIn, rowIn, f.front, Option.elim_some, AddMonoidHom.id_apply, ← map_sum C.tag, ← map_add, sum_sub_distrib, sum_ite_eq', tr]
      refine congrArg _ ((sub_add_eq_add_sub ..).trans (congrArg (· - _) ?_))
      exact lock_sum ok okΓ X key.1.2 okL (f.panel ▸ ok.helpers.2.2.2 r) ..
    have side : o ∈ Γ.honest X.crew ↔ o ∉ Γ.C := by simp [Parties.honest, ho]
    refine ⟨fun y hy => ?_, fun y hy => ?_, ?_⟩
    · simp only [shape, List.mem_map, mem_toList] at hy
      obtain ⟨a, ha, rfl⟩ := hy; exact rows a ha o ho
    · simp only [shape, Option.mem_def] at hy
      split_ifs at hy with z; cases hy
      by_contra e
      obtain ⟨s, e⟩ := Option.ne_none_iff_exists'.1 e
      obtain ⟨⟨c, R, v', w', y, x⟩, -⟩ := h.seeds _ s e
      obtain ⟨-, _, e, rfl, -⟩ := (h.sent _ o (x o y)).1
      cases f.unique e
      obtain ⟨-, _, e, -, rfl, -, a, b⟩ := (h.sent _ j (x j hj)).1
      cases f.unique e; cases a.symm.trans rep; cases b.symm.trans ans
      exact x j hj new
    simp only [show (shape C K).members (k, .lock α X.crew (X.panel \ C.bad) v w o) = Γ.honest X.crew from rfl, total, claim, f.front, Option.bind_some]
    by_cases a : o ∈ Γ.C
    · simp only [if_pos a, if_neg fun b => side.1 b a]
      exact fun κ => by rw [Front.lockKey, if_pos a, sub_zero]
    simp only [if_neg a, if_pos (side.2 a)]
    by_cases c : Agrees B α v w
    · simp only [if_pos c, show (v.top, w.2, w.1) = B.truth α from c, Option.elim_some, sub_sub_cancel_left, implies_true]
    · rw [if_neg c]
      have ne := (value_inj X.κ key.pub.2 v.chal).ne (Ne.symm c)
      refine ⟨(k, .pair α o), if_pos (side.2 a), fun γ => ?_⟩
      rw [← mean_ind_eq, mean_map]
      refine le_trans (mean_ind_mono _ fun κ _ z => ?_) (mean_keys okL (k, o) ne (γ.2.2.2.2.1 + X.knownLock v.chal o))
      have := congrArg (·.2.2.2.2.1) z
      simp only [shape, Cast.tag, AddMonoidHom.comp_apply, AddMonoidHom.inr_apply, AddMonoidHom.inl_apply, AddMonoidHom.coe_fst, AddMonoidHom.coe_snd,
        Front.lockKey, if_neg a] at this
      rw [← this]; abel
end HelpersCores.Wire
