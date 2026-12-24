import Sylvanite.Proof.Math.Passwords.Aided.Defs
/-!
Tools for Mid.lean: `Leaves`, a property of every result a program can return, and what each call does to the numbers
of keys, held keys and sessions.
-/
open ENNReal
namespace Sylvanite.Pw
open Final Final.Model Final.Uc
open Sylvanite.Comp hiding pure

section
variable {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} {α β γ δ σ τ : Type}

abbrev Leaves (P : α → Prop) (c : Comp Q R α) : Prop := SP (fun _ => 0) (fun _ _ => True) P c 0

theorem Leaves.any (c : Comp Q R α) : Leaves (fun _ => True) c := SP.of_cost (Cost.zero c)
theorem Leaves.map' (c : Comp Q R α) {f : α → β} {P : β → Prop} (h : ∀ a, P (f a)) : Leaves P (f <$> c) :=
  SP.map (Leaves.any c) fun a _ => h a

theorem Leaves.bind {P : α → Prop} {T : β → Prop} {c : Comp Q R α} {f : α → Comp Q R β} (h : Leaves P c)
    (hf : ∀ a, P a → Leaves T (f a)) : Leaves T (c >>= f) := SP.bind h hf le_rfl
theorem Leaves.map {P : α → Prop} {T : β → Prop} {c : Comp Q R α} {f : α → β} (h : Leaves P c)
    (hf : ∀ a, P a → T (f a)) : Leaves T (f <$> c) := SP.map h hf le_rfl

end

variable {Leak O : Type} {M : Model Bytes H} {W : World Bytes H O} (hard : Stretch → Bytes → Bytes → Bytes)
  (S : Scheme Bytes H Leak) (X : Simulator M W Leak) (ver : Bool)

def Unmoved (f g : Uc.Fn) : Prop := g.keys = f.keys ∧ g.held = f.held ∧ g.sessions = f.sessions

theorem spend_same {f g : Uc.Fn} {i t n} (h : f.spend i t n = some g) : Unmoved f g := by
  unfold Fn.spend at h
  split_ifs at h <;> cases h <;> exact ⟨rfl, rfl, rfl⟩

theorem sim_same (q s) : Leaves (fun o => Unmoved s.2 o.2.2) (Uc.sim X q s) := by
  refine Leaves.map (SP.sim (fit := fun _ _ => True) (w := fun _ => 0) (Unmoved s.2) ?_ (Leaves.any _) ⟨rfl, rfl, rfl⟩)
    fun _ e => e.2
  rintro ((e | q | p) | ⟨i, t, x⟩) f hf <;> simp only [access]
  · exact Leaves.map' _ fun _ => ⟨trivial, hf⟩
  · exact Leaves.map' _ fun _ => ⟨trivial, hf⟩
  · split
    exacts [⟨trivial, hf⟩, Leaves.map' _ fun _ => ⟨trivial, hf⟩]
  · split
    · rename_i g e
      have := spend_same e
      exact Leaves.map' _ fun _ => ⟨trivial, this.1.trans hf.1, this.2.1.trans hf.2.1, this.2.2.trans hf.2.2⟩
    · exact ⟨trivial, hf⟩

theorem settle_same {pre v s r u} {f g : Uc.Fn} {is} (h : f.settle pre v s r u = some (is, g)) : Unmoved f g := by
  simp only [Fn.settle, Option.bind_eq_bind, Option.pure_def] at h
  split at h <;> obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.1 h <;> obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.1 h <;>
    split at h <;> (try split at h) <;> obtain ⟨_, e, h⟩ := Option.bind_eq_some_iff.1 h <;> cases h <;>
    first | exact spend_same e | (cases e; exact ⟨rfl, rfl, rfl⟩)

/-- The numbers of keys, held keys and sessions grow by `a`, `b`, `c`. -/
def Grown (a b c : ℕ) (f g : Uc.Fn) : Prop :=
  g.keys.length = f.keys.length + a ∧ g.held.length = f.held.length + b ∧ g.sessions.length = f.sessions.length + c

theorem gen_ends (s : HS X) : Leaves (fun o => Grown 1 0 0 s.2.2 o.2.2.2 ∧ ∀ x ∈ o.1, x.1 = s.2.2.keys.length)
    (hcall hard S X ver (.oprf .gen) s) := by
  refine Leaves.map (P := fun o => Grown 1 0 0 s.2.2 o.2.2) ((sim_same X _ _).bind ?_) fun o e => ⟨e, by simp +contextual⟩
  rintro ⟨⟨l, k⟩, t, f⟩ ⟨a, b, c⟩
  exact ⟨by simp [show f.keys = _ from a], congrArg _ b, congrArg _ c⟩

theorem corrupt_ends (i) (s : HS X) : Leaves (fun o => Grown 0 0 0 s.2.2 o.2.2.2) (hcall hard S X ver (.oprf (.corrupt i)) s) := by
  obtain ⟨l, t, f⟩ := s
  simp only [hcall, fcall, functionality]
  split
  · exact ⟨rfl, rfl, rfl⟩
  · exact Leaves.map (sim_same X (.inr (.corrupt i)) (t, _)) fun o e => ⟨congrArg _ e.1, congrArg _ e.2.1, congrArg _ e.2.2⟩

theorem eval_ends (i t r) (s : HS X) : Leaves (fun o => Grown 0 0 0 s.2.2 o.2.2.2) (hcall hard S X ver (.oprf (.evaluate i t r)) s) := by
  simp only [hcall, fcall, functionality]
  split
  · exact ⟨rfl, rfl, rfl⟩
  refine Leaves.map (P := fun o => Unmoved s.2.2 o.2.2) ((sim_same X _ _).bind ?_)
    fun o e => ⟨congrArg _ e.1, congrArg _ e.2.1, congrArg _ e.2.2⟩
  rintro ⟨⟨l, ok⟩, u, f⟩ e
  dsimp only
  split
  · exact e
  refine (sim_same X _ _).bind ?_
  rintro ⟨resp, u', f'⟩ e'
  have g : Unmoved f (f.grant S.reqId S.nOut i t r) := by unfold Fn.grant; split <;> exact ⟨rfl, rfl, rfl⟩
  exact ⟨e'.1.trans (g.1.trans e.1), e'.2.1.trans (g.2.1.trans e.2.1), e'.2.2.trans (g.2.2.trans e.2.2)⟩

theorem load_ends (pk r) (s : HS X) : Leaves (fun o => Grown 0 1 0 s.2.2 o.2.2.2 ∧ (∀ x ∈ o.1, x = s.2.2.held.length) ∧
    ∀ l, Mid.last X (o.2, l) = o.1) (hcall hard S X ver (.oprf (.validate pk r)) s) := by
  refine Leaves.map (P := fun o => Grown 0 1 0 s.2.2 o.2.2 ∧
    o.2.2.held = s.2.2.held ++ [o.1.2]) ((sim_same X _ _).bind ?_) fun o e => ⟨e.1, by simp +contextual, fun l => ?_⟩
  · rintro ⟨⟨l, k⟩, t, f⟩ ⟨a, b, c⟩
    exact ⟨⟨congrArg _ a, by simp [show f.held = _ from b], congrArg _ c⟩, by simp [show f.held = _ from b]⟩
  · simp only [Mid.last, e.2]
    cases o.1.2 <;> simp

theorem start_ends (k t x) (s : HS X) : Leaves (fun o => Grown 0 0 1 s.2.2 o.2.2.2 ∧ ∀ y ∈ o.1, y.2 = s.2.2.sessions.length)
    (hcall hard S X ver (.oprf (.blind k t x)) s) := by
  obtain ⟨l, u, f⟩ := s
  refine Leaves.map (P := fun o => Grown 0 0 1 f o.2.2) ?_ fun o e => ⟨e, by simp +contextual⟩
  simp only [fcall, functionality]
  split
  · exact ⟨rfl, rfl, by simp⟩
  refine (sim_same X _ _).bind ?_
  rintro ⟨⟨l, k⟩, t, f⟩ ⟨a, b, c⟩
  exact ⟨congrArg _ a, congrArg _ b, by simp [show f.sessions = _ from c]⟩

theorem fin_ends (j r) (s : HS X) : Leaves (fun o => Grown 0 0 0 s.2.2 o.2.2.2) (hcall hard S X ver (.oprf (.finalize j r)) s) := by
  obtain ⟨l, u, f⟩ := s
  refine Leaves.map (P := fun o => Grown 0 0 0 f o.2.2) ?_ fun o e => e
  simp only [fcall, functionality]
  split
  · exact ⟨rfl, rfl, rfl⟩
  split
  · exact ⟨rfl, rfl, rfl⟩
  refine (sim_same X _ _).bind ?_
  rintro ⟨⟨l, v⟩, t, f'⟩ ⟨a, b, c⟩
  dsimp only at a b c ⊢
  split
  · exact ⟨congrArg _ a, congrArg _ b, by simp [c]⟩
  · rename_i e
    have z : Unmoved { f' with sessions := _ } _ := settle_same (Option.ite_none_right_eq_some.1 e).2
    exact Leaves.map' _ fun _ => ⟨congrArg _ (z.1.trans a), congrArg _ (z.2.1.trans b), by simp [z.2.2, c]⟩

end Sylvanite.Pw
