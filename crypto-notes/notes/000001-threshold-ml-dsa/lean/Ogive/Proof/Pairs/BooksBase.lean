import Ogive.Proof.Plan.PairsSteps
/-! # Books for two pairs: events are unique, and which facts a trace allows -/
noncomputable section
namespace Ogive.Pairs.Sym.Ledger
open Classical Finset Function Common
open Ogive.Pairs.Front (InB)
open scoped ENNReal
variable {slots : Bool} {Γ : Setting} {ℓ ℓ' : Trace slots Γ} {x y : Op slots Γ}

theorem fine_of_mem (h : Sound ℓ) (m : x ∈ ℓ) : ∃ ℓ', (∀ z ∈ ℓ', z ∈ ℓ) ∧ Fine ℓ' x := by
  induction ℓ with
  | nil => cases m
  | cons z ℓ ih =>
    rcases List.mem_cons.1 m with rfl | m
    · exact ⟨ℓ, fun _ => List.mem_cons_of_mem _, h.1⟩
    · obtain ⟨ℓ', s, f⟩ := ih h.2 m; exact ⟨ℓ', fun z r => List.mem_cons_of_mem _ (s z r), f⟩
theorem fine_pair (h : Sound ℓ) (m : x ∈ ℓ) (m' : y ∈ ℓ) : x = y ∨ (∃ ℓ', y ∈ ℓ' ∧ Fine ℓ' x) ∨ ∃ ℓ', x ∈ ℓ' ∧ Fine ℓ' y := by
  induction ℓ with
  | nil => cases m
  | cons z ℓ ih =>
    rcases List.mem_cons.1 m with rfl | n <;> rcases List.mem_cons.1 m' with e | n'
    exacts [.inl e.symm, .inr (.inl ⟨ℓ, n', h.1⟩), .inr (.inr ⟨ℓ, n, e ▸ h.1⟩), ih h.2 n n']
section Unique
variable (h : Sound ℓ) {pid pid' d d' ct ch label : Hash} {S S' : Seats slots Γ} {i l l' : Γ.Party} {a a' K K' k k' : ℕ} {δ δ' : Key} {b : Bool} {c : Node}
include h
theorem seated (m : .mark (.seat pid S) ∈ ℓ) : Seated _ S := let ⟨_, _, f⟩ := fine_of_mem h m; f.1
theorem seat_eq (m : .mark (.seat pid S) ∈ ℓ) (m' : .mark (.seat pid S') ∈ ℓ) : S = S' := by
  rcases fine_pair h m m' with e | ⟨_, r, f⟩ | ⟨_, r, f⟩
  exacts [by cases e; rfl, (f.2 _ r).symm, f.2 _ r]
theorem home_seat (m : .mark (.home d pid S) ∈ ℓ) : .mark (.seat pid S) ∈ ℓ := let ⟨_, s, f⟩ := fine_of_mem h m; s _ f.1
theorem home_eq (m : .mark (.home d pid S) ∈ ℓ) (m' : .mark (.home d pid' S') ∈ ℓ) : pid = pid' ∧ S = S' := by
  rcases fine_pair h m m' with e | ⟨_, r, f⟩ | ⟨_, r, f⟩
  exacts [by cases e; exact ⟨rfl, rfl⟩, ⟨(f.2 _ _ r).1.symm, (f.2 _ _ r).2.symm⟩, f.2 _ _ r]
theorem token_eq (m : .mark (.token i label pid a K) ∈ ℓ) (m' : .mark (.token i label pid' a' K') ∈ ℓ) : pid = pid' ∧ a = a' ∧ K = K' := by
  rcases fine_pair h m m' with e | ⟨_, r, f⟩ | ⟨_, r, f⟩
  exacts [by cases e; exact ⟨rfl, rfl, rfl⟩, by obtain ⟨rfl, rfl, rfl⟩ := f _ _ _ r; exact ⟨rfl, rfl, rfl⟩, f _ _ _ r]
theorem took_eq (m : .mark (.took i pid δ) ∈ ℓ) (m' : .mark (.took i pid δ') ∈ ℓ) : δ = δ' := by
  rcases fine_pair h m m' with e | ⟨_, r, f⟩ | ⟨_, r, f⟩
  exacts [by cases e; rfl, (f _ r).symm, f _ r]
theorem opens_eq (m : .mark (.opens i l pid a K ct) ∈ ℓ) (m' : .mark (.opens i l' pid' a' K' ct) ∈ ℓ) : pid = pid' ∧ a = a' ∧ K = K' := by
  rcases fine_pair h m m' with e | ⟨_, r, f⟩ | ⟨_, r, f⟩
  exacts [by cases e; exact ⟨rfl, rfl, rfl⟩, (f.2 _ _ _ _ r).elim, (f.2 _ _ _ _ r).elim]
theorem side_ne (m : .mark (.side d true) ∈ ℓ) (m' : .mark (.side d false) ∈ ℓ) : False := by
  rcases fine_pair h m m' with e | ⟨_, r, f⟩ | ⟨_, r, f⟩
  exacts [(by cases e), f r, f r]
theorem bit_ne (m : .mark (.bit d k true) ∈ ℓ) (m' : .mark (.bit d k false) ∈ ℓ) : False := by
  rcases fine_pair h m m' with e | ⟨_, r, f⟩ | ⟨_, r, f⟩
  exacts [(by cases e), f r, f r]
theorem link_eq (m : .mark (.link ch d k) ∈ ℓ) (m' : .mark (.link ch d' k') ∈ ℓ) : d = d' ∧ k = k' := by
  rcases fine_pair h m m' with e | ⟨_, r, f⟩ | ⟨_, r, f⟩
  exacts [by cases e; exact ⟨rfl, rfl⟩, ⟨(f _ _ r).1.symm, (f _ _ r).2.symm⟩, f _ _ r]
theorem step_eq (m : .mark (.step d c k) ∈ ℓ) (m' : .mark (.step d c k') ∈ ℓ) : k = k' := by
  rcases fine_pair h m m' with e | ⟨_, r, f⟩ | ⟨_, r, f⟩
  exacts [by cases e; rfl, (f _ r).symm, f _ r]
theorem known_eq (m : .mark (.known d δ) ∈ ℓ) (m' : .mark (.known d δ') ∈ ℓ) : δ = δ' := by
  rcases fine_pair h m m' with e | ⟨_, r, f⟩ | ⟨_, r, f⟩
  exacts [by cases e; rfl, (f _ r).symm, f _ r]
end Unique

/-! ## Places -/
section Places
variable {S : Seats slots Γ} (h : Seated _ S)
include h
theorem seated_inj : Injective S := by
  obtain ⟨a, b, c, d, e, f⟩ := h
  have a' := a.ne; have b' := b.ne
  have n (i j : Γ.Party) (x : i ∈ Γ.team) (y : j ∉ Γ.team) : i ≠ j := fun e => y (e ▸ x)
  have n1 := n _ _ c e; have n2 := n _ _ c f; have n3 := n _ _ d e; have n4 := n _ _ d f
  have four (p : Fin 4) : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 := by revert p; decide
  intro p q r
  rcases four p with rfl | rfl | rfl | rfl <;> rcases four q with rfl | rfl | rfl | rfl <;>
    first | rfl | exact absurd r ‹_› | exact absurd r.symm ‹_›
theorem inB_iff (p : Fin 4) : InB (S p) ↔ groupOf p = hidden Γ := by
  obtain ⟨-, -, c, d, e, f⟩ := h
  unfold InB hidden
  fin_cases p <;> by_cases u : Γ.u ∈ Γ.team <;> simp_all [groupOf]
theorem honest_inA : ∃ b, S (inA Γ b) ≠ Γ.u := by
  by_contra c
  push Not at c
  exact (by decide : ∀ g : Fin 2, seat (g + 1) 0 ≠ seat (g + 1) 1) _ (seated_inj h ((c 0).trans (c 1).symm))
theorem group_inB : ∀ i ∈ S.group (hidden Γ), InB i := by
  intro i m
  obtain ⟨p, r, rfl⟩ := mem_image.1 m
  refine (inB_iff h p).2 (Fin.ext ?_)
  exact (mem_filter.1 r).2
end Places
theorem groupOf_inA (b : Fin 2) : groupOf (inA Γ b) ≠ hidden Γ := by unfold inA; generalize hidden Γ = g; revert g b; decide
theorem groupOf_inB (b : Fin 2) : groupOf (inB Γ b) = hidden Γ := by unfold inB; generalize hidden Γ = g; revert g b; decide
theorem place_cases (p : Fin 4) : ∃ b, p = inB Γ b ∨ p = inA Γ b := by unfold inA inB; generalize hidden Γ = g; revert g p; decide
theorem mate_mate (p : Fin 4) : mateOf (mateOf p) = p := by revert p; decide
theorem not_inB_u : ¬ InB Γ.u := by unfold InB; tauto

/-! ## Facts -/
variable (ℓ) (A : Mat) (s : Pair) (g : Table slots Γ)
def Unlocked (h : Hd slots Γ) : Prop := ∃ l, .unlock l ∈ ℓ ∧ h ∈ l
def LookOk : Look slots Γ → Prop
  | .salted pid a K i l ct => .mark (.opens i l pid a K ct) ∈ ℓ | .string _ _ p => groupOf p = hidden Γ | _ => True
def Allowed : (terms slots Γ A s).Fact → Prop
  | .has h _ => Hd.Open h ∨ Hd.late h ∧ Unlocked ℓ h ∨ Hd.plain h ∧ Shows ℓ h ∨ Hd.single h
  | .at h _ => Proper ℓ g h ∧ (Hd.Open h ∨ Hd.late h ∧ Unlocked ℓ h)
  | .seen b _ => (∀ h ∈ Look.reads b, Proper ℓ g h) ∧ LookOk ℓ b
/-- What keeps a handle that is written later hidden. -/
def Hidden : Hd slots Γ → Prop
  | .com pid S p a K => Sealed ℓ pid a K (S p) ∧ ¬ Unlocked ℓ (.com pid S p a K) | .shf _ S d₁ .. => Secret ℓ S d₁ | _ => True
structure Ctx (facts : List (terms slots Γ A s).Fact) : Prop where
  sound : Sound ℓ
  allowed : ∀ φ ∈ facts, Allowed ℓ A s g φ
variable {ℓ A s g}
section Mono
variable (sub : ∀ z ∈ ℓ, z ∈ ℓ')
include sub
theorem follows_mono {pid S d k b c} (h : Follows ℓ pid S d k b c) : Follows ℓ' pid S d k b c := by
  cases c <;> exact ⟨sub _ h.1, sub _ h.2⟩
theorem proper_mono {h : Hd slots Γ} (p : Proper ℓ g h) : Proper ℓ' g h := by
  rcases h with _ | _ | _ | _ | _ | _ | _ | _ | _ | ⟨_, _, _, _ | _ | _⟩ | _ | _ | _
  exacts [p, p, p, p, ⟨p.1, sub _ p.2⟩, sub _ p, ⟨p.1, sub _ p.2.1, p.2.2.imp_right (sub _)⟩, ⟨p.1, sub _ p.2.1, sub _ p.2.2⟩, ⟨sub _ p.1, sub _ p.2⟩,
    ⟨sub _ p.1, sub _ p.2⟩, ⟨sub _ p.1, follows_mono sub p.2⟩, ⟨sub _ p.1, follows_mono sub p.2⟩, ⟨sub _ p.1, follows_mono sub p.2⟩,
    ⟨sub _ p.1, sub _ p.2⟩, ⟨sub _ p.1, follows_mono sub p.2⟩]
theorem shows_mono {h : Hd slots Γ} (p : Shows ℓ h) : Shows ℓ' h := by
  cases h with
  | str pid S x => cases x <;> first | exact p | exact p.imp (sub _) (sub _)
  | under pid S l δ x => cases x <;> refine p.imp_right (Or.imp_right fun q => ?_) <;> first | exact sub _ q | exact q.imp (sub _) (sub _)
  | gate i l ct => obtain ⟨a, b, c, q⟩ := p; exact ⟨a, b, c, sub _ q⟩
  | shf => exact sub _ p
  | _ => trivial
theorem unlocked_mono {h : Hd slots Γ} (p : Unlocked ℓ h) : Unlocked ℓ' h := let ⟨l, a, b⟩ := p; ⟨l, sub _ a, b⟩
theorem allowed_mono {φ} (p : Allowed ℓ A s g φ) : Allowed ℓ' A s g φ := by
  cases φ with
  | has h v => exact p.imp_right (Or.imp (And.imp_right (unlocked_mono sub)) (Or.imp_left (And.imp_right (shows_mono sub))))
  | «at» h z => exact ⟨proper_mono sub p.1, p.2.imp_right (And.imp_right (unlocked_mono sub))⟩
  | seen b y => exact ⟨fun h m => proper_mono sub (p.1 h m), by cases b <;> first | exact p.2 | exact sub _ p.2⟩
end Mono

/-! ## The tariff -/
def Near (z : Ora slots Γ) : Hd slots Γ → Prop
  | .str pid S x => ∃ k, z = onH (.stream k pid (S.group (hidden Γ)) x) | .under _ _ _ _ x => ∃ k, z = onH (x.at k)
  | .shf _ _ d₁ _ k => ∃ c, z = onH (.shift c d₁ k) | .ch _ _ d .first => ∃ G m m', z = onH (.begin d G m m')
  | .ch _ _ _ (.root x _) => ∃ ks, z = onH (.chain x true ks) | .sho _ _ _ (.inl x) _ => ∃ ks, z = onH (.shows x ks)
  | .slo _ S _ (.inl x) _ p y => ∃ w, z = onH (.slot x w (S p) y) | _ => False
def Salted (z : Ora slots Γ) : Hd slots Γ → Prop | .com pid S p a K => ∃ sd, z = onH (.commit pid a K (S p) sd) | _ => False
def Twin : Hd slots Γ → Hd slots Γ → Prop | .under _ _ _ _ x, .under _ _ _ _ x' => x = x' | _, _ => False
variable (A s) in
def tariff : (terms slots Γ A s).Tariff where
  ask z h := (if Near z h then 1 / 2 ^ 256 else 0) + (if Salted z h then 1 / 2 ^ 384 else 0) + 1 / 2 ^ 512
  pair h h' := (if Twin h h' then 1 / 2 ^ 256 else 0) + 1 / 2 ^ 512
  test _ := 1 / 2 ^ 256
  γ := 1 / 2 ^ 512
/-! ## The parts -/
variable (slots Γ A s)
def PriceAsk : Prop := ∀ (g : Table slots Γ) ℓ facts, Ctx ℓ A s g facts → ∀ (h : Hd slots Γ) z, Proper ℓ g h → ¬ h.Open → Hidden ℓ h → Askable z →
  Terms.price facts ((terms slots Γ A s).point h · = z) ≤ (tariff A s).ask z h
/-- For a tag, the facts hold the value of its token. Other handles pass. -/
def Told (g : Table slots Γ) (facts : List (terms slots Γ A s).Fact) : Hd slots Γ → Prop
  | .tag pid a K i => Terms.Fact.has (𝒯 := terms slots Γ A s) (.tok pid a K i) (g (onH (.token pid a K i))) ∈ facts | _ => True
def PricePair : Prop := ∀ (g : Table slots Γ) ℓ facts, Ctx ℓ A s g facts → ∀ h h' : Hd slots Γ, h ≠ h' → Proper ℓ g h → Proper ℓ g h' → ¬ h.Open ∨ ¬ h'.Open →
  Told slots Γ A s g facts h → Told slots Γ A s g facts h' →
  (Terms.price facts fun a => (terms slots Γ A s).point h a = (terms slots Γ A s).point h' a) ≤ (tariff A s).pair h h'
def PriceTest : Prop := ∀ (g : Table slots Γ) ℓ facts, Ctx ℓ A s g facts → ∀ t : Test slots Γ, (∀ h ∈ t.uses, Proper ℓ g h) →
  (∀ pid S d₁ x, t = .coin pid S d₁ x → Secret ℓ S d₁) → Terms.price facts ((terms slots Γ A s).holds t) ≤ 1 / 2 ^ 256
def Peaks : Prop := (∀ z : Ora slots Γ, Terms.peak (𝒯 := terms slots Γ A s) ((terms slots Γ A s).ν z) ((terms slots Γ A s).mark z) ≤ 1 / 2 ^ 512) ∧
  ∀ h : Hd slots Γ, Terms.peak (𝒯 := terms slots Γ A s) ((terms slots Γ A s).μ h) ((terms slots Γ A s).stamp h) ≤ 1 / 2 ^ 512
def Totals : Prop := ∀ (g : Table slots Γ) ℓ (τ : (terms slots Γ A s).State), Sound ℓ → τ.Tidy → (∀ h ∈ τ.made, Proper ℓ g h) →
  (tariff A s).total τ ≤ owed (τ.count + τ.tried.length)
end Ogive.Pairs.Sym.Ledger
