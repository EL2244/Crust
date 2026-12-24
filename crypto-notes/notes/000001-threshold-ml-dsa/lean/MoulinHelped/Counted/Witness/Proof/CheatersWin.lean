import Common.Hops.Proof.LawPlay
import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Moulin.Counted.MetSize
import MoulinHelped.Counted.Cheaters
import MoulinHelped.Proof.Game.Real.WLiftPos
import MoulinHelped.Proof.Packed.Base
import MoulinHelped.Witness.Bytes.Rare
open Common Common.Hop Cost.Met Shared.Gauss Moulin.Proof.Box MoulinHelped.Approvals MoulinHelped.OnBytes
noncomputable section
set_option maxRecDepth 4000
namespace MoulinHelped.Counted.Cheaters.Witness
open Classical Finset Shared.Games Moulin.Proof Common MoulinHelped
open Cost.Data (code)
open Common (Game)
open Common.Hop (Seen logger raise)
open MoulinHelped.OnBytes (Aim whole met Odd)
variable {Q Q' α β σ : Type} {R : Q → Type} {R' : Q' → Type} {P : Q → Prop} {P' : Q' → Prop}

def Meets (P : Q → Prop) : Prog Q R α → Prop
  | .ret _ => False | .draw _ k => ∀ b, Meets P (k b) | .ask x k => P x ∨ ∀ r, Meets P (k r)
theorem Meets.bind (f : α → Prog Q R β) : ∀ {p : Prog Q R α}, Meets P p → Meets P (p.bind f)
  | .draw .., h => fun b => (h b).bind f
  | .ask .., h => h.imp id fun h r => (h r).bind f
theorem meets_after {f : α → Prog Q R β} (h : ∀ a, Meets P (f a)) : ∀ p : Prog Q R α, Meets P (p.bind f)
  | .ret a => h a
  | .draw _ k => fun b => meets_after h (k b)
  | .ask _ k => .inr fun r => meets_after h (k r)
theorem Meets.serve {h : (x : Q) → σ → Prog Q' R' (R x × σ)} (H : ∀ x s, P x → Meets P' (h x s)) :
    ∀ {p : Prog Q R α} (s), Meets P p → Meets P' (p.serve h s)
  | .draw .., s, u => fun b => (u b).serve H s
  | .ask x k, s, u => u.elim (fun e => (H x s e).bind _) fun u =>
      meets_after (f := fun r : R x × σ => (k r.1).serve h r.2) (fun r => (u r.1).serve H r.2) (h x s)
theorem Meets.via {h : (x : Q) → Prog Q' R' (R x)} (H : ∀ x, P x → Meets P' (h x)) : ∀ {p : Prog Q R α}, Meets P p → Meets P' (p.via h)
  | .draw .., u => fun b => (u b).via H
  | .ask x _, u => u.elim (fun e => (H x e).bind _) fun u => meets_after (fun r => (u r).via H) _
theorem Meets.mono {T : Q → Prop} (H : ∀ x, P x → T x) : ∀ {p : Prog Q R α}, Meets P p → Meets T p
  | .draw .., u => fun b => (u b).mono H
  | .ask .., u => u.imp (H _) fun u r => (u r).mono H
theorem Meets.right {Z Z₀ : Type} {V : Z → Type} {V₀ : Z₀ → Type} {z : Z} :
    ∀ {p : Prog (Q ⊕ Z) (Two R V) α}, Meets (· = .inr z) p → Meets (· = .inr (.inr z)) (Common.right (V₀ := V₀) p)
  | .draw .., u => fun b => (u b).right
  | .ask (.inl _) _, u => u.imp nofun fun u r => (u r).right
  | .ask (.inr _) _, u => u.imp (fun e => by cases e; rfl) fun u r => (u r).right
theorem Meets.comp {I I' I'' Q'' α' α'' : Type} {R'' : Q'' → Type} {L : Layer I R α I' R' α'} {L' : Layer I' R' α' I'' R'' α''}
    {x s y} {T : Q'' ⊕ L.Z ⊕ L'.Z → Prop} (h : Meets (· = y) (L.host x s.1)) (H : ∀ t, Meets T (L'.inner L.V y t)) :
    Meets T ((L.comp L').host x s) := (h.serve (fun _ t e => e ▸ H t) s.2).bind _
variable (g : (x : Q) → R x)
theorem log_keeps : ∀ (p : Prog Q R α) (l : Seen R), ∀ r ∈ (fixed g (p.serve (logger fun _ => true) l)).support, l ⊆ r.2
  | .ret _, _, _, h => by rewrite [(PMF.mem_support_pure_iff _ _).1 h]; exact fun _ => id
  | .draw _ k, l, r, h => let ⟨b, _, h⟩ := (PMF.mem_support_bind_iff _ _ _).1 h; log_keeps (k b) l r h
  | .ask x k, l, r, h => fun _ m => log_keeps (k (g x)) (⟨x, g x⟩ :: l) r h (List.mem_cons_of_mem _ m)
theorem Meets.log : ∀ {p : Prog Q R α} (l : Seen R), Meets P p →
    ∀ r ∈ (fixed g (p.serve (logger fun _ => true) l)).support, ∃ x, P x ∧ ⟨x, g x⟩ ∈ r.2
  | .draw .., l, u, r, h => let ⟨b, _, h⟩ := (PMF.mem_support_bind_iff _ _ _).1 h; (u b).log l r h
  | .ask x k, l, u, r, h => u.elim (fun e => ⟨x, e, log_keeps g (k (g x)) (⟨x, g x⟩ :: l) r h List.mem_cons_self⟩)
      fun u => (u (g x)).log (⟨x, g x⟩ :: l) r h
theorem leaves_after {T : β → Prop} {f : α → Prog Q R β} (h : ∀ a, Leaves T (f a)) : ∀ p : Prog Q R α, Leaves T (p.bind f)
  | .ret a => h a
  | .draw _ k => fun b => leaves_after h (k b)
  | .ask _ k => fun r => leaves_after h (k r)
theorem leaves_serve {T : α → Prop} (h : (x : Q') → σ → Prog Q R (R' x × σ)) : ∀ {p : Prog Q' R' α} (s), Leaves T p →
    ∀ r ∈ (fixed g (p.serve h s)).support, T r.1
  | .ret _, _, u, _, e => by rw [(PMF.mem_support_pure_iff _ _).1 e]; exact u
  | .draw .., s, u, r, e => let ⟨b, _, e⟩ := (PMF.mem_support_bind_iff _ _ _).1 e; leaves_serve h s (u b) r e
  | .ask x k, s, u, r, e => by
    have e : r ∈ (fixed g (h x s >>= fun y => (k y.1).serve h y.2)).support := e
    rw [fixed_bind] at e
    obtain ⟨y, -, e⟩ := (PMF.mem_support_bind_iff _ _ _).1 e
    exact leaves_serve h y.2 (u y.1) r e
theorem chance_pos {I : Type} (Γ : Game I R α) (g : (z : Γ.Z) → Γ.V z) (hg : ∀ z, g z ∈ (Γ.ν z).support) {A : I → Prog Q R α}
    {T : α → Prop} (hA : ∀ i, Leaves T (A i)) (h : ∀ a s, T a → ∀ b ∈ (fixed g (raise (Γ.last a s))).support, b = true) :
    0 < Γ.chance A := by
  rw [chance_eq]
  refine ENNReal.toReal_pos ?_ (PMF.apply_ne_top _ _)
  rw [← PMF.mem_support_iff]
  refine ByteMove.Wit.lift_fixed_sub_lazy g hg _ _ (fun _ _ h => by simp at h) ?_
  obtain ⟨b, e⟩ := (fixed g (Γ.play A)).support_nonempty
  refine (?_ : b = true) ▸ e
  unfold Game.play play at e
  rw [fixed_bind] at e
  obtain ⟨y, -, e⟩ := (PMF.mem_support_bind_iff _ _ _).1 e
  rw [fixed_bind] at e
  obtain ⟨r, e₁, e⟩ := (PMF.mem_support_bind_iff _ _ _).1 e
  exact h r.1 r.2 (leaves_serve g _ _ (hA y.1) r e₁) b e

variable {G : Setup} (k : Kit G) (level : ℕ)
def bare : Game (Party G → Bytes) (Approvals.Reply (G := G)) (End G) :=
  let Γ : Game _ _ (End G) := (approvalLayer k fun o => tested o.1).comp (OnBytes.game k level)
  { Γ with last := fun o s => (o.2.2 || ·) <$> Γ.last o s }
def Rare : (z : (bare k level).Z) → (bare k level).V z → Prop | .inr z, y => OnBytes.Odd k level z y | _, _ => False
def Ripe (z : (bare k level).Z) : Prop := ∃ v ∈ ((bare k level).ν z).support, Rare k level z v
def table (z : (bare k level).Z) : (bare k level).V z :=
  if h : Ripe k level z then h.choose else ((bare k level).ν z).support_nonempty.some
theorem table_fair (z) : table k level z ∈ ((bare k level).ν z).support := by
  unfold table; split_ifs with h
  exacts [h.choose_spec.1, Set.Nonempty.some_mem _]
theorem table_rare {z} (h : Ripe k level z) : Rare k level z (table k level z) := by
  unfold table; rw [dif_pos h]; exact h.choose_spec.2
theorem ripe_h (y : Bytes) : Ripe k level (.inr (.inl (.inr (.inr (.h y))))) :=
  ⟨fun _ => 255, PMF.mem_support_uniformOfFintype (α := Out) _, Witness.short_high⟩
theorem core_meets (last : α → State G → Box.X Bool) (z s) :
    Meets (· = .inr z) ((core last).host (.inl (.move (.online (.ora z)))) s) := .inl rfl
theorem vault_meets (last : α → State G → Box.X Bool) (z s) :
    Meets (· = Sum.inr (Sum.inr z)) (((vault false (Party G → Bytes) α).comp (core last)).host (.ora z) s) :=
  Meets.comp (L := vault false _ α) (L' := core last) (y := Sum.inl (Sum.inl (.move (.online (.ora z))))) (Or.inl rfl)
    fun t => (core_meets last z t).right
theorem above_meets (last : α → State G → Box.X Bool) (z s) :
    Meets (· = Sum.inr (Sum.inr (Sum.inr z))) ((above k last).host (.ora z) s) :=
  Meets.comp (L := wire k α) (L' := (vault false _ α).comp (core last)) (y := Sum.inl (.ora z)) (Or.inl rfl)
    fun t => (vault_meets last z t).right
theorem bytes_meets (last : α → State G → Box.X Bool) (z s) :
    Meets (· = Sum.inr (Sum.inl (Sum.inr (Sum.inr z)))) ((onBytes k last).host (.ora z) s) :=
  Meets.comp (L := above k last) (L' := (safe k true).comp (kemGame k)) (above_meets k last z s.1) fun _ => Or.inl rfl
theorem game_meets (z s) :
    Meets (· = Sum.inr (Sum.inl (Sum.inr (Sum.inr z)))) ((OnBytes.game k level).host (.ora z) s) := by
  unfold OnBytes.game; exact bytes_meets k _ z s
theorem Meets.inner {I I' α' Z₀ : Type} {L : Layer I R α I' R' α'} (V₀ : Z₀ → Type) {x t z} (h : Meets (· = Sum.inr z) (L.host x t)) :
    Meets (· = Sum.inr (Sum.inr z)) (L.inner V₀ (.inl x) t) := h.right
theorem Meets.last {I I' I'' Q'' α' α'' : Type} {R'' : Q'' → Type} {L : Layer I R α I' R' α'} {L' : Layer I' R' α' I'' R'' α''}
    {a s} {U : Q' ⊕ L.Z → Prop} {T : Q'' ⊕ L.Z ⊕ L'.Z → Prop} (h : Meets U (L.last a s.1)) (H : ∀ y t, U y → Meets T (L'.inner L.V y t)) :
    Meets T ((L.comp L').last a s) := (h.serve H s.2).bind _
def Low : Empty ⊕ Empty ⊕ (OnBytes.game k level).Z → Prop | .inr z => Ripe k level z | _ => False
theorem low_h (y : Bytes) : Low k level (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (.h y)))))) := ripe_h k level y
theorem gate_meets (o : ℕ × File) (a s) : Meets (fun x => ∃ y, x = Sum.inl (.ora (.h y)))
    ((approvalLayer k fun o : End G => tested o.1).last (.inr (.inl o), a) s) :=
  Or.inr fun _ => Or.inr fun _ => Or.inl ⟨_, rfl⟩
theorem Meets.raise {Z : Type} {V : Z → Type} {U : Empty ⊕ Z → Prop} {T : Z → Prop} {p : Prog (Empty ⊕ Z) (Two Nothing V) α}
    (h : Meets U p) (H : ∀ z, U (.inr z) → T z) (f : α → β) : Meets T (Hop.raise (f <$> p)) :=
  Meets.via (fun x e => by cases x with | inl x => exact x.elim | inr z => exact Or.inl (H z e)) (h.bind _)
theorem logged_true {I : Type} (Γ : Game I R α) (o fin) (g : (z : Γ.Z) → Γ.V z) (a s) {T : Γ.Z → Prop} (m : Meets T (raise (Γ.last a s.1)))
    (H : ∀ b t l z, T z → ⟨z, g z⟩ ∈ l → fin b t l) :
    ∀ b ∈ (fixed g (raise ((Γ.logged o (fun _ => true) fin).last a s))).support, b = true := by
  intro b hb
  change b ∈ (fixed _ (raise (lower (_ <$> _)))).support at hb
  rw [raise_lower, fixed_map, PMF.mem_support_map_iff] at hb
  obtain ⟨r, hr, rfl⟩ := hb
  obtain ⟨z, hz, hl⟩ := m.log g s.2 r hr
  exact decide_eq_true (H _ _ _ z hz hl)
theorem logged_pos {I : Type} (Γ : Game I R α) (o fin) (g : (z : Γ.Z) → Γ.V z) (hg : ∀ z, g z ∈ (Γ.ν z).support) {A : I → Prog Q R α}
    {U : α → Prop} (hA : ∀ i, Leaves U (A i)) {T : Γ.Z → Prop} (m : ∀ a s, U a → Meets T (raise (Γ.last a s)))
    (H : ∀ b t l z, T z → ⟨z, g z⟩ ∈ l → fin b t l) : 0 < (Γ.logged o (fun _ => true) fin).chance A :=
  chance_pos (Γ.logged o (fun _ => true) fin) g hg hA fun a s u => logged_true Γ o fin g a s (m a s.1 u) H
attribute [local irreducible] Meets
theorem last_meets (o : ℕ × File) (a s) : Meets (Low k level)
    (((approvalLayer k fun o : End G => tested o.1).comp (OnBytes.game k level)).last (.inr (.inl o), a) s) :=
  Meets.last (L := approvalLayer k fun o : End G => tested o.1) (L' := OnBytes.game k level) (gate_meets k o a s.1)
    fun _ t ⟨y, e⟩ => e ▸ ((game_meets k level (.h y) t).inner _).mono fun _ e => e ▸ low_h k level y
theorem bare_meets (o : ℕ × File) (a s) : Meets (Ripe k level) (raise ((bare k level).last (.inr (.inl o), a) s)) :=
  (last_meets k level o a s).raise (T := Ripe k level) (fun _ => id) (a.2 || ·)
theorem whole_eq : ∃ fin, OnBytes.whole k level = (bare k level).logged isOra (fun _ => true) fin ∧
    ∀ b t l z v, Rare k level z v → ⟨z, v⟩ ∈ l → fin b t l := by
  unfold OnBytes.whole
  refine ⟨_, rfl, fun _ _ _ z _ h hl => Or.inr ⟨_, hl, ?_⟩⟩
  rcases z with z | z
  exacts [z.elim, h]
theorem whole_pos {A} (o : ℕ × File) (hA : ∀ i, Leaves (fun a => a.1 = .inr (.inl o)) (A i)) : 0 < (OnBytes.whole k level).chance A := by
  obtain ⟨fin, e, h⟩ := whole_eq k level
  rw [e]
  refine logged_pos (bare k level) _ _ (table k level) (table_fair k level) hA (T := Ripe k level) ?_
    fun _ _ _ z hz hl => h _ _ _ z _ (table_rare k level hz) hl
  rintro ⟨_, a⟩ s rfl
  exact bare_meets k level o a s

def act : CorruptReply G := ⟨[], ∅, ⟨0, 0, 0, 0, 0⟩, [], [], 0, none, false, 0, ∅, false, []⟩
def file : ℕ × File := (0, ⟨[], [], 0, 0, []⟩, ⟨[], 0, fun _ => false⟩)
theorem key_size (r : Key) : (code r).size = 258 := (bytes_size' (List.ofFn r)).trans (by rw [List.length_ofFn])
theorem act_size : (code (.inr (.inr act) : Call G)).size ≤ 2 ^ 20 := by
  have a := key_size 0; have b := vec_size' 0; have c := bytes_size' []
  have d : (code (∅ : Finset (Party G))).size = 1 := by
    show (code (Finset.sort (∅ : Finset (Party G)) (· ≤ ·))).size = _; rw [sort_empty]; rfl
  show 2 + (2 + (1 + ((code (∅ : Finset (Party G))).size + (1 + (1 + (1 + ((code (0 : Key)).size + (code (0 : Vec 6 Fq)).size + 1) + 1) + 1) + 1 +
    ((code ([] : Bytes)).size + ((code ([] : Bytes)).size + (1 + (1 + (1 + (1 + ((code (∅ : Finset (Party G))).size + (1 + 1 + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) +
      1) + 1) + 1) + 1) + 1 ≤ _
  simp only [List.length_nil] at c; omega
theorem file_le (o : ℕ × File) (h : o.1 = 0 ∧ o.2.1.committee = [] ∧ o.2.1.name = [] ∧ o.2.1.origin = [] ∧ o.2.2.ct = []) :
    (code (.inr (.inl o) : Aim)).size ≤ 2 ^ 20 := by
  obtain ⟨_, ⟨_, _, rho, T, _⟩, _, z, u⟩ := o
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
  have a := key_size rho; have b := vec_size' T; have c := bytes_size' []
  have d := fun_size' z fun _ => fq_size' _
  have e := fun_size' (b := 2) u fun i => by cases u i <;> decide
  show 2 + (1 + (1 + ((code ([] : Bytes)).size + ((code ([] : Bytes)).size + ((code rho).size + ((code T).size +
    (code ([] : Bytes)).size + 1) + 1) + 1) + 1 + ((code ([] : Bytes)).size + ((code z).size + (code u).size + 1) + 1) + 1) + 1) + 1) + 1 ≤ _
  simp only [List.length_nil] at c; omega
theorem file_size : (code (.inr (.inl file) : Aim)).size ≤ 2 ^ 20 := file_le file ⟨rfl, rfl, rfl, rfl, rfl⟩
end MoulinHelped.Counted.Cheaters.Witness
