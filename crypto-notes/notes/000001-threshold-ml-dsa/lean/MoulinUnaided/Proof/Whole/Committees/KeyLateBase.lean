import MoulinUnaided.Proof.Whole.Channels.KeyLateBase
import MoulinUnaided.Proof.Whole.Committees.KeyPlan
open _root_.Common Common.Coin Moulin.Engine
noncomputable section
namespace MoulinUnaided.Whole.Pairwise.OnHosts.After
open Classical Finset
variable {Q σ α β ι : Type} {R : Q → Type} {H : Bytes → Out} {S : (x : Q) → σ → M (R x × σ)}

variable {G : Setup} {T : Kinds} {N : Hosts G} {I₀ Q₀ : Type} {R₀ : Q₀ → Type} {B : Net G T I₀ R₀} [Under B] {K : Kem} {f : Prf G T} {sk : Host N → Bytes} {tab : Slot N → Bytes}
def Ext (A : Ora N T → Prop) (F F' : Table N T) : Prop :=
  (∀ y a, F y = some a → F' y = some a) ∧ ∀ y, (F' y).isSome → (F y).isSome ∨ A y
theorem Ext.refl (A : Ora N T → Prop) (F : Table N T) : Ext A F F := ⟨fun _ _ => id, fun _ => .inl⟩
theorem Ext.trans {A : Ora N T → Prop} {F F' F'' : Table N T} (h : Ext A F F') (h' : Ext A F' F'') : Ext A F F'' :=
  ⟨fun y a e => h'.1 y a (h.1 y a e), fun y e => (h'.2 y e).elim (h.2 y) .inr⟩
theorem Ext.mono {A A' : Ora N T → Prop} {F F' : Table N T} (h : Ext A F F') (h' : ∀ y, A y → A' y) : Ext A' F F' :=
  ⟨h.1, fun y e => (h.2 y e).imp_right (h' y)⟩
theorem Ext.isSome {A : Ora N T → Prop} {F F' : Table N T} (h : Ext A F F') {y} (e : (F y).isSome) : (F' y).isSome := by
  obtain ⟨a, e⟩ := Option.isSome_iff_exists.1 e
  rw [h.1 y a e]; rfl
theorem value_post (v : Vault N T) (h : ℕ) (x : Input G T) (F : Table N T) :
    Post H (random K sk) (v.value (N := N) f h x) F fun a F' =>
      Ext (fun y => ∃ k, v.key h = .inr k ∧ y = .named k x) F F' ∧ ∀ k, v.key h = .inr k → F' (.named k x) = some a := by
  unfold Vault.value
  cases e : v.key h with
  | inl k => exact .pure ⟨.refl _ _, by simp⟩
  | inr k =>
    refine Post.call (x := Ora.named k x) fun o ho => ?_
    simp only [random, lazily] at ho
    split at ho
    · next a ha =>
      obtain rfl := (PMF.mem_support_pure_iff _ _).1 ho
      exact ⟨.refl _ _, fun k' e' => by cases e'; exact ha⟩
    · next ha =>
      rw [lawM_map] at ho
      obtain ⟨a, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ho
      refine ⟨⟨fun y b hb => ?_, fun y hy => ?_⟩, fun k' e' => by cases e'; simp⟩
      · have : y ≠ .named k x := by rintro rfl; rw [ha] at hb; cases hb
        exact (Function.update_of_ne this ..).trans hb
      · by_cases hk : y = .named k x
        · exact .inr ⟨k, rfl, hk⟩
        · exact .inl (by simpa only [Function.update_of_ne hk] using hy)
variable {seals : Bool} {z : B.sight.St} {v : Vault N T} {F : Table N T}
theorem svc_post {y : Svc N T} {P : y.Reply → Ground B N → Prop}
    (h : Post H (random K sk) (vault f 3 tab y v) F fun r F' => P r.1 (z, r.2, F')) :
    Post H (server K f sk tab seals) (svc y) (z, v, F) P := Post.call fun o ho => by
  simp only [server, lawM_map] at ho
  obtain ⟨r, hr, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ho
  exact h r hr
def Read (A : Ora N T → Prop) (w w' : Ground B N) : Prop := w'.1 = w.1 ∧ w'.2.1 = w.2.1 ∧ Ext A w.2.2 w'.2.2
theorem Read.refl (A : Ora N T → Prop) (w : Ground B N) : Read A w w := ⟨rfl, rfl, .refl _ _⟩
theorem Read.trans {A : Ora N T → Prop} (w w' w'' : Ground B N) (h : Read A w w') (h' : Read A w' w'') : Read A w w'' :=
  ⟨h'.1.trans h.1, h'.2.1.trans h.2.1, h.2.2.trans h'.2.2⟩
theorem eval_post {A : Ora N T → Prop} (w : Ground B N) (h : ℕ) (x : Input G T) (hx : ∀ e, x ≠ .echo e)
    (hA : ∀ k, w.2.1.key h = .inr k → A (.named k x)) :
    Post H (server K f sk tab seals) (svc (.eval h x)) w fun a w' =>
      Read A w w' ∧ ∀ k, w.2.1.key h = .inr k → w'.2.2 (.named k x) = some a := by
  obtain ⟨z, v, F⟩ := w
  refine svc_post (.map ((value_post v h x F).mono fun a F' e => ⟨⟨rfl, ?_, e.1.mono ?_⟩, e.2⟩))
  · cases x <;> first | rfl | exact (hx _ rfl).elim
  · rintro _ ⟨k, hk, rfl⟩; exact hA k hk
theorem test_post (w : Ground B N) (h : ℕ) (e : Heard G T) (t : Block) :
    Post H (server K f sk tab seals) (svc (.test h e t)) w fun a w' =>
      Read (fun y => ∃ k e, y = .named k (.echo e)) w w' ∧ (a → ∀ k, w.2.1.key h = .inr k → (k, e) ∈ w.2.1.sent) := by
  obtain ⟨z, v, F⟩ := w
  refine svc_post ?_
  simp only [vault]
  split_ifs with hu
  · exact .pure ⟨.refl _ _, by simp⟩
  · refine .map ((value_post v h _ F).mono fun a F' e' => ⟨⟨rfl, rfl, e'.1.mono ?_⟩, fun _ k hk => ?_⟩)
    · rintro _ ⟨k, -, rfl⟩; exact ⟨k, e, rfl⟩
    · by_contra hs; exact hu ⟨le_rfl, k, hk, hs⟩
theorem flag_false (v : Vault N T) {p : Prop} (h : ¬ p) : v.flag p = ((), v) := by simp [Vault.flag, h]
theorem agree_post (w : Ground B N) {h h' : ℕ} (e : w.2.1.key h = w.2.1.key h') :
    Post H (server K f sk tab seals) (svc (.agree h h')) w fun _ w' => w' = w := by
  obtain ⟨z, v, F⟩ := w
  refine svc_post ?_
  simp only [vault]
  rw [flag_false _ (not_not.2 e)]
  exact .pure rfl
theorem lost_post {g : Ghost B.sight} (hg : Lawful' H g) (p : Lay B N α) (w : Ground B N) (hw : g.lost w.1.2) :
    Post H (server K f sk tab seals) p w fun _ w' => g.lost w'.1.2 := by
  refine Post.keeps (I := fun w : Ground B N => g.lost w.1.2) (fun x w hw o ho => ?_) p w hw
  obtain ⟨z, v, F⟩ := w
  have net {β : Type} (p : Coin.Prog B.Q₀ B.R₀ β) := Post.keeps (S := B.answer) hg.stays p z.2 hw
  cases x <;> simp only [server, lawM_map] at ho
  case logged | sealed => obtain rfl := (PMF.mem_support_pure_iff _ _).1 ho; exact hw
  case refit => obtain rfl := (PMF.mem_support_pure_iff _ _).1 ho; exact hg.stays' _ _ _ _ _ _ hw
  case svc => obtain ⟨r, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ho; exact hw
  case ora => obtain ⟨r, hr, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ho; exact hg.stays _ _ hw r hr
  all_goals obtain ⟨r, hr, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ho; exact net _ r hr
theorem go_post (x : B.Q) (y : Dealt) (w : Ground B N) :
    Post H (server K f sk tab seals) (Coin.call (Low.go x y)) w fun r w' => (r, w'.1) ∈ (B.goes B.below H x y w.1).support ∧ w'.2 = w.2 := by
  obtain ⟨z, v, F⟩ := w
  refine Post.call fun o ho => ?_
  simp only [server, lawM_map] at ho
  obtain ⟨r, hr, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ho
  exact ⟨(PMF.mem_support_map_iff _ _ _).2 ⟨r, hr, rfl⟩, rfl⟩
end MoulinUnaided.Whole.Pairwise.OnHosts.After
