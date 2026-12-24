import Proof.Link.Hash
import Proof.Kem.Final
import Proof.Top.Hashing
/-! # What the symbolic execution of a top-level function needs of the functions that it calls -/
namespace PQ.Port
open NistP.Edge PQ.Top Dsa.C
open Spec.Keccak (real)

variable {ι : Type} {P : Program} {f : String} {μ : Meaning}

/-- The premise of the executor for a function of the program. -/
def Enters (P : Program) (X : ι → Outside) (Λ : ι → Leak) (f : String) (μ : ι → Meaning) (g0 : Sig) : Prop :=
  (∀ w i, ¬(μ w).fails i) ∧ ∀ g, Like g0 g → (∀ w, Like (μ w).sig g) →
    (∀ w, Serves P (X w) (Λ w) f { μ w with sig := g }) ∧ (True → Timely P X Λ f μ g)

theorem TouchingWith.like {X Λ s g} (h : TouchingWith P X Λ f μ s) (like : Like μ.sig g) (fixed : μ.sig.params.all (!isFree ·) = true) :
    TouchingWith P X Λ f { μ with sig := g } s := by
  have e := Kem.like_eq like fixed
  obtain ⟨⟨_, _, _, _, _⟩, _, _, _, _⟩ := μ
  obtain ⟨_, _, _, _, _⟩ := g
  obtain rfl := like.1
  cases e
  exact h

theorem Touchingly.enters {X Λ g0} {μ : ι → Meaning} (h : Touchingly P X Λ f μ) (nf : ∀ w i, ¬(μ w).fails i)
    (fixed : ∀ w, (μ w).sig.params.all (!isFree ·) = true) : Enters P X Λ f μ g0 := by
  obtain ⟨s, h⟩ := h
  refine ⟨nf, fun g _ like => ⟨fun w m a i h1 h2 h3 h4 h5 => ?_, fun _ => .inr ⟨fixed, s, fun w => (h w).like (like w) (fixed w)⟩⟩⟩
  obtain ⟨v, m', ev, r⟩ := (h w).like (like w) (fixed w) m a i h1 h2 h3 h4 h5
  exact ⟨v, m', _, ev, trivial, r⟩

theorem Steadily.enters {X Λ g0} {μ : ι → Meaning} (nf : ∀ w i, ¬(μ w).fails i) (h : ∀ g, Like g0 g → Steadily P X Λ f fun w => { μ w with sig := g }) :
    Enters P X Λ f μ g0 := ⟨nf, fun g l _ => ⟨(h g l).serves, fun _ => .inl (h g l)⟩⟩

/-- An external function, called as a function of the program is. -/
theorem Touchingly.outside {X Λ} {μ : ι → Meaning} (out : P.funcs.lookup f = none) (h : ∀ w, Obeys (X w) f (μ w) ∧ Shows (Λ w) f (μ w)) :
    Touchingly P X Λ f μ := by
  refine ⟨fun _ a s t => spelled s ++ t ++ [.call f a], fun w m a i _ fit _ hi pre => ?_⟩
  have ex : ∃ b, Fills ((μ w).sig.inCells m a) b := ⟨i, hi ▸ fills_iff.2 rfl⟩
  obtain ⟨j, o, v, m', k1, k2, k3, k4, k5, k6, k7, k8⟩ := (h w).1 m a (fits_wide fit) ex fun b hb => fills_iff.1 (hi ▸ hb) ▸ pre
  cases fills_iff.1 (hi ▸ k1)
  have := (h w).2 m a _ (fits_wide fit) ex fun b hb => congrArg _ (fills_iff.1 (hi ▸ hb))
  exact ⟨v, m', by dsimp only; rw [← this]; exact .outside out k2, .inl ⟨o, k3, k4, k5⟩, k6, k7, fun b x => (k8 b x).imp_right fun z => ⟨z.1, .inr z.2⟩⟩

theorem Steady.tighten {X Λ} (h : Steady P X Λ f μ) (nf : ∀ i, ¬μ.fails i) (e : μ.sig.tight = μ.sig) (d : μ.sig.dropped.all (·.isNone) = true) :
    Steady P X Λ f μ.tight := by
  simp only [Meaning.tight, e, pad_none _ d]
  obtain ⟨s, h⟩ := h
  refine ⟨s, fun m a i h1 h2 h3 h4 h5 => ?_⟩
  obtain ⟨v, m', l, k1, k2, k3, k4⟩ := h m a i h1 h2 h3 h4 h5
  exact ⟨v, m', l, k1, k2, .inl (k3.resolve_right fun x => nf _ x.2.1), k4⟩

/-- The function satisfies its contract, without slack, in the linked program. -/
def Made (f : String) (μ : Meaning) : Prop := ∀ P ∈ forms, ∃ shown, ∀ X Λ, TouchingWith P X Λ f μ.tight shown

def isExported (f : String) : Bool := "fastpq_".toList.isPrefixOf f.toList

theorem Made.named {Q ρ o} (c : forms.all (holds · Q ρ o) = true) (h : Touching Q nowhere silent f μ.tight) : Made (ρ f) μ :=
  fun P k => h.moved (List.all_eq_true.1 c P k) fun _ => id

theorem Made.of {Q file T o} (c : forms.all (holds · Q (linkName file T) o) = true) (e : isExported f = true) (h : Touching Q nowhere silent f μ.tight) :
    Made f μ := exported (file := file) (P := T) e ▸ named c h

theorem Made.hand (e : isExported f = true) (h : Steady Hand.own nowhere silent f μ.tight) : Made f μ := .of own_in e (.of h)

def Single (f : String) (r n : Nat) : Prop := (1 ≤ n ∧ n ≤ 12) ∧ (f = pair.a ∧ r = 17 ∨ f = pair.b ∧ r = 21)

theorem Single.routine [Perm] {r n} (h : Single f r n) : pair.Routines f ((Common.one true r n).meaning 0) :=
  ⟨n, h.1, by rcases h.2 with ⟨a, rfl⟩ | ⟨a, rfl⟩; exacts [.inl ⟨a, rfl⟩, .inr ⟨a, rfl⟩]⟩

/-- A form of the library in a family of worlds, in which Keccak and `memcmp` do their work. -/
structure Setting where
  ι : Type
  P : Program
  π : ι → Perm
  X : ι → Outside
  Λ : ι → Leak
  form : P ∈ forms
  compare : ∀ w f μ, compares f μ → Obeys (X w) f μ ∧ Shows (Λ w) f μ
  hash : ∀ f r n, Single f r n → Touchingly P X Λ f fun w => (@Common.meaning (π w) 0 (.one true r n)).tight
  message : ∀ T g, Like (@Dsa.messageState real T 0).sig g → Steadily P X Λ "message_state" fun w => { @Dsa.messageState (π w) T 0 with sig := g }

def Performs (f : String) (μ : Perm → Meaning) : Prop := ∀ (Z : Setting), Touchingly Z.P Z.X Z.Λ f fun w => (μ (Z.π w)).tight

theorem Made.makes (h : Made f μ) : Performs f fun _ => μ := fun Z => (h _ Z.form).imp fun _ k _ => k _ _
theorem Single.makes {r n} (h : Single f r n) : Performs f (@Common.meaning · 0 (.one true r n)) := fun Z => Z.hash f r n h

def Hashing.setting (h : Hashing) {X Λ} (k : ∀ f μ, compares f μ → Obeys X f μ ∧ Shows Λ f μ) : Setting where
  ι := Unit
  P := image
  π _ := real
  X _ := X
  Λ _ := Λ
  form := .head _
  compare _ := k
  hash _ _ _ s := (Touching.of (Steady.tighten (h.linked s.routine) (fun _ => id) rfl rfl)).imp fun _ k _ => k
  message _ g like := (h.message g like).imp fun _ k _ => k

def calls (π : Perm) (f : String) (μ : Meaning) : Prop := compares f μ ∨ pair.Routines f μ

def apart : Setting where
  ι := World calls
  P := withoutKeccak image
  π := World.π
  X := World.X
  Λ := World.Λ
  form := .tail _ (.head _)
  compare w f μ k := w.ok f μ (.inl k)
  hash f r n s := .outside (by rw [lookup_without, if_pos (by rcases s.2 with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> decide)]) fun w => by
    have := w.ok _ _ (.inr (@Single.routine f w.π r n s))
    have d : ∀ i, pad (Keccak.oneSig true 0 r n).dropped i = i := fun i => pad_none i rfl
    simp only [Meaning.tight, Common.meaning, onWords, d] at this ⊢
    exact this
  message T g like :=
    have o (w : World calls) (n a b) := w.ok _ _ (.inr (@Single.routine pair.a w.π 17 n ⟨⟨a, b⟩, .inl ⟨rfl, rfl⟩⟩))
    (message_only (.of_check (by decide +kernel)) (by decide +kernel) msgPlan.quiet (fun w n a b => (o w n a b).1) g like).follow fun w => letI := w.π
      follows (fun n a b => (o w n a b).1) fun n a b => (o w n a b).2

/-- One trace function for the worlds of any setting. -/
def Proceeds (f : String) (μ : Perm → Meaning) : Prop := ∀ (Z : Setting) g, Like (μ real).sig g →
  ∃ shown : Nat → List Val → List Bytes × View → List Event,
    ∀ w, ServesWith Z.P (Z.X w) (Z.Λ w) f { μ (Z.π w) with sig := g } fun n a s l => l = shown n a (sight μ (Z.π w) s)

theorem Proceeds.hides {μ} (h : Proceeds f μ) : Hides (withoutKeccak image) calls f μ := h apart
theorem Proceeds.steady {μ X Λ} (h : Proceeds f μ) (a : Hashing) (k : ∀ f μ, compares f μ → Obeys X f μ ∧ Shows Λ f μ) (g) (like : Like (μ real).sig g) :
    Steady image X Λ f { μ real with sig := g } := let ⟨s, h⟩ := h (a.setting k) g like; ⟨fun n a x => s n a (sight μ real x), h ()⟩

/-- All calls by contract but those of `memcmp` stay in the program. -/
def entered : List Nat → Bool
  | [2, _] => false
  | _ => true

theorem no_memcmp (Z : Setting) : Z.P.funcs.lookup "memcmp" = none := (lookup_form Z.form (by decide)).trans (by decide +kernel)

theorem Proceeds.of {M : Perm → List Nat → Meaning} {μ : Perm → Meaning} {own sig g0 used hints F t} {fs : List (String × Func)}
    (hs : ∀ π tag, (M π tag).sig = sig tag)
    (env : ∀ (Z : Setting), (envOf image.globs g0 used (tightBy sig own) entered hints).All Z.P Z.X Z.Λ (fun w => tightened (M (Z.π w)) own) True)
    (found : ((f, F) :: fs).map (fun e => image.funcs.lookup e.1) = ((f, F) :: fs).map fun e => some e.2)
    (kept : ((f, F) :: fs).all (·.1 ∉ keccak) = true) (e : (μ real).sig = g0)
    (run : whole (envOf image.globs g0 used (tightBy sig own) entered hints) fs g0 F = t)
    (s : ∀ g, Like g0 g → Settles M (t.loosen (droppedBy sig own)) μ g) : Proceeds f μ := fun Z g like => by
  have found := fun x h => (lookup_form Z.form (of_decide_eq_true (List.all_eq_true.1 kept x h))).trans (List.map_inj_left.1 found x h)
  obtain ⟨ω, s⟩ := s g (e ▸ like)
  refine whole_blind (μ := fun w => μ (Z.π w)) (env Z) (fun e h => found e (List.mem_cons_of_mem _ h)) (found _ (List.mem_cons_self ..)) (e ▸ like)
    (fun w => sight μ (Z.π w)) ω fun w i l p => ?_
  rw [run]
  exact calm_tight (funext (hs _) ▸ s _ i l p)

def oneBare (r n : Nat) : Meaning := { sig := Keccak.oneSig true 0 r n, pre _ := True, post _ _ := True }
def oneLanes (r n : Nat) : List (StateTerm × Nat) := finalLanes (Keccak.lone true) r 1 n (List.range 25)

theorem one_same [Perm] (r n) : ((Common.one true r n).meaning 0).Same ((oneBare r n).hashing 0 (oneLanes r n)) :=
  ⟨rfl, rfl, rfl, fun i o li _ => by
    simp only [Common.meaning, onWords, Meaning.hashing, oneBare, oneLanes, exists_eq_left, true_and, List.drop_zero,
      eval_final ((worded_one ..).flat li), Keccak.oneResult]⟩

theorem proved {api} (h : Hashing) (linked : Linked image (api real)) (blind : Blind (withoutKeccak image) calls api) : Proved library api := by
  rw [library_eq]
  refine ⟨linked, ⟨compares, fun f μ k l => ∃ r n, Single f r n ∧ μ = oneBare r n ∧ k = 0 ∧ l = oneLanes r n,
      fun _ _ _ _ ⟨_, _, s, a, _, b⟩ => a ▸ b ▸ small_one (Nat.le_trans s.1.2 (by decide))⟩, rfl, ?_, fun π => obeyed ?_ ?_,
    blind.mono fun π X Λ o f μ c => ?_⟩
  · rintro f _ _ _ ⟨r, n, s, rfl, rfl, rfl⟩
    refine ⟨by rcases s.2 with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> decide, fun _ => id, fun X Λ => ?_⟩
    obtain ⟨t, k⟩ := h.linked (X := X) (Λ := Λ) s.routine
    refine ⟨t, fun m a i h1 h2 h3 h4 h5 => ?_⟩
    obtain ⟨v, m', l, k1, k2, k3, k4⟩ := k m a i h1 h2 h3 h4 h5
    obtain ⟨o, p, oc, st⟩ := k3.resolve_right fun x => x.2.1
    exact ⟨v, m', l, k1, k2, .inl ⟨o, ((one_same r n).post i o (sizes_of h2 h4) (out_sizes h2 oc st)).1 p, oc, st⟩, k4⟩
  · rintro f _ (⟨-, n, rfl⟩ | ⟨_, _, _, ⟨r, n, -, rfl, rfl, rfl⟩, rfl⟩)
    · exact ⟨memcmp_total n, rfl⟩
    · exact ⟨hashing_total ((@one_same real r n).total (Common.total _ rfl)), by simp [Meaning.hashing, oneBare, Keccak.oneSig, Sig.tidy, Param.both, Param.input, spansApart]⟩
  · rintro f _ _ m m' args (⟨e, n, rfl⟩ | ⟨_, _, _, ⟨r, n, s, rfl, rfl, rfl⟩, rfl⟩) (⟨e', n', rfl⟩ | ⟨_, _, _, ⟨r', n', s', rfl, rfl, rfl⟩, rfl⟩) a b
    · cases (a.const (i := 2) rfl).symm.trans (b.const (i := 2) rfl); rfl
    · rcases s'.2 with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> exact absurd e (by decide)
    · rcases s.2 with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> exact absurd e' (by decide)
    · cases (a.const (i := 2) rfl).symm.trans (b.const (i := 2) rfl)
      rcases s.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases s'.2 with ⟨e, rfl⟩ | ⟨e, rfl⟩ <;> first | rfl | exact absurd e (by decide)
  · rcases c with c | ⟨n, hn, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact o f μ (.inl c)
    · exact (one_same 17 n).obeyed (o _ _ (.inr ⟨_, _, _, ⟨17, n, ⟨hn, .inl ⟨rfl, rfl⟩⟩, rfl, rfl, rfl⟩, rfl⟩))
    · exact (one_same 21 n).obeyed (o _ _ (.inr ⟨_, _, _, ⟨21, n, ⟨hn, .inr ⟨rfl, rfl⟩⟩, rfl, rfl, rfl⟩, rfl⟩))

end PQ.Port
