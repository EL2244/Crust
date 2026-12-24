import Refine.MoulinMajorityFull.Proof.ClaimKeepsWordBase
import Refine.MoulinMajorityFull.Proof.RelayBase
import MoulinMajority.Proof.Approvals.GateBase
open MoulinMajority MoulinMajority.Approvals
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Common
variable {G : Setup} {β γ : Type}

section
variable (X : Tables)
def WpR (p : D G β) (d : Hosts G) (P : Option β → Hosts G → Prop) : Prop :=
  ∀ r d', Approvals.Path (RealAct X) (p d) () (r, d') () → P r d'
variable {X} {d : Hosts G} {P : Option β → Hosts G → Prop}
theorem wpR_ret {r : Option β} {d' : Hosts G} {p : D G β} (e : p d = .ret (r, d')) : WpR X p d P ↔ P r d' :=
  ⟨fun u => u r d' (e ▸ ⟨rfl, rfl⟩), fun u r₁ d₁ v => by rw [e] at v; obtain ⟨e₁, -⟩ := v; cases e₁; exact u⟩
theorem wpR_pure (a : β) : WpR X (pure a) d P ↔ P (some a) d := wpR_ret rfl
theorem wpR_failure : WpR X (failure : D G β) d P ↔ P none d := wpR_ret rfl
theorem wpR_get {P : Option (Hosts G) → Hosts G → Prop} : WpR X get d P ↔ P (some d) d := wpR_ret rfl
theorem wpR_modify {P : Option Unit → Hosts G → Prop} (f : Hosts G → Hosts G) :
    WpR X (modify f) d P ↔ P (some ⟨⟩) (f d) := wpR_ret rfl
theorem wpR_need {P : Option Unit → Hosts G → Prop} (c : Prop) :
    WpR X (Approvals.need c) d P ↔ (c → P (some ()) d) ∧ (¬ c → P none d) := by
  unfold Approvals.need; split_ifs with u <;> simp [wpR_pure, wpR_failure, u]
theorem wpR_bind {α : Type} (p : D G α) (f : α → D G β) : WpR X (p >>= f) d P ↔
    WpR X p d fun r d₁ => match r with | some a => WpR X (f a) d₁ P | none => P none d₁ := by
  have e : (p >>= f) d = p d >>= fun r => match r.1 with | some a => f a r.2 | none => .ret (none, r.2) := by
    show (p d >>= fun r => _) = _
    congr 1; funext ⟨r, s⟩; cases r <;> rfl
  unfold WpR; rw [e]; simp only [path_bind]
  constructor
  · intro u r d₁ v; cases r
    · exact u _ _ ⟨_, _, v, rfl, rfl⟩
    · exact fun r' d' w => u _ _ ⟨_, _, v, w⟩
  · rintro u r d' ⟨⟨r₁, d₁⟩, z₁, v, w⟩; have := u _ _ v; cases r₁
    · obtain ⟨e₁, -⟩ := w; cases e₁; exact this
    · exact this _ _ w
theorem wpR_map {α : Type} (f : α → β) (p : D G α) : WpR X (f <$> p) d P ↔ WpR X p d fun r => P (r.map f) := by
  rw [← bind_pure_comp, wpR_bind]
  exact forall₂_congr fun r _ => imp_congr_right fun _ => by cases r <;> simp [wpR_pure]
theorem wpR_pass (x : ByteMove G) (f : x.Reply → Option β) :
    WpR X (Approvals.pass x f) d P ↔ ∀ y, RealAct X x () y () → P (f y) d :=
  ⟨fun u y v => u _ _ ⟨y, (), v, rfl, rfl⟩, fun u r d' ⟨y, z₁, v, e, e'⟩ => by cases e; cases e'; exact u y v⟩
theorem wpR_ora (z : Moulin.Proof.Box.Ora) {P : Option z.Ans → Hosts G → Prop} : WpR X (ora z) d P ↔ P (some (X.ora z)) d := by
  rw [ora, wpR_pass]; exact ⟨fun u => u _ rfl, fun u y v => by cases v; exact u⟩
theorem wpR_hashed {P : Option Bytes → Hosts G → Prop} (w : String) (parts : List Bytes) :
    WpR X (hashed w parts) d P ↔
      P (some (List.ofFn (X.call (.hash (encode (label w :: parts)))))) (d.saw [encode (label w :: parts)]) :=
  ⟨fun u => u _ _ ⟨_, (), rfl, rfl, rfl⟩, fun u r d' ⟨y, z₁, v, e, e'⟩ => by cases v; cases e; cases e'; exact u⟩
theorem WpR.mono {p : D G β} {P'} (u : WpR X p d P) (v : ∀ r d', P r d' → P' r d') : WpR X p d P' :=
  fun _ _ w => v _ _ (u _ _ w)
end

section
variable (k : Kit G) (X : Tables)
def WpD (p : Dn G γ) (d : Hosts G) (P : γ → Hosts G → Prop) : Prop :=
  ∀ r d', Approvals.Path (GateAct k X) p d r d' → P r d'
variable {k X} {d : Hosts G} {P : γ → Hosts G → Prop}
theorem wpD_pure (a : γ) : WpD k X (pure a) d P ↔ P a d :=
  ⟨fun u => u a d ⟨rfl, rfl⟩, fun u r d' ⟨e, e'⟩ => by subst e e'; exact u⟩
theorem wpD_bind {α : Type} (p : Dn G α) (f : α → Dn G γ) :
    WpD k X (p >>= f) d P ↔ WpD k X p d fun a d₁ => WpD k X (f a) d₁ P := by
  unfold WpD; simp only [path_bind]
  exact ⟨fun u a d₁ v r d' w => u r d' ⟨a, d₁, v, w⟩, fun u r d' ⟨a, d₁, v, w⟩ => u a d₁ v r d' w⟩
theorem wpD_map {α : Type} (f : α → γ) (p : Dn G α) : WpD k X (f <$> p) d P ↔ WpD k X p d fun a => P (f a) := by
  rw [← bind_pure_comp, wpD_bind]; simp only [wpD_pure]
theorem wpD_saying (w : OperatorCall G) {P : Option Unit → Hosts G → Prop} :
    WpD k X (saying w) d P ↔ WpR X (w.answer k) d P := by
  unfold WpD WpR saying below
  constructor
  · intro u r d' v; exact u r d' ⟨r, d', v, rfl, rfl⟩
  · intro u r d' hp
    obtain ⟨y, d₁, v, e, e'⟩ := hp
    cases e; cases e'; exact u _ _ v
end
end Refine.MoulinMajorityFull
