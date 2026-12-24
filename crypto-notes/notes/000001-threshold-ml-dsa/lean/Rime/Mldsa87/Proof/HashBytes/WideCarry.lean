import Rime.Mldsa87.Proof.HashBytes.CtlSpec
import Rime.Mldsa87.Proof.HashBytes.OneBase
import Rime.Mldsa87.Proof.HashBytes.Stray
import Rime.Mldsa87.Witness.Live.KeyZero
import Rime.Proof.Bound.Wit
open Common.Hop Rime.Mldsa87.Encoding
noncomputable section
namespace Rime.Mldsa87.Wide.Carry
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Mldsa87.Whole
open Rime.Live (Play Goes onGame mem_bind mem_pure fixed_lower plays_of script)
open Rime.Bound (layered layered_shadow mass_one after_caps script_calls wins_by map_map)
section
variable {Z Z' α : Type} {V : Z → Type} {V' : Z' → Type}
theorem proper_carry {good : Z → Prop} {rare : (z : Z) → V z → Prop} {g : (z : Z') → V' z} {τ : (z : Z) → V z}
    {r : (z : Z) → Prog Z' V' (V z)} (h : ∀ z, good z → fixed g (r z) = .pure (τ z)) (n : ∀ z, ¬ rare z (τ z)) {p : Prog Z V α} {P}
    (u : Proper good rare p P) : ∀ a ∈ (fixed τ p).support, a ∈ (fixed g (p.via r)).support ∧ P a := by
  induction p with
  | ret b => intro a ha; obtain rfl := (PMF.mem_support_pure_iff ..).1 ha; exact ⟨ha, u⟩
  | draw q k ih =>
    intro a ha
    obtain ⟨b, hb, ha⟩ := (PMF.mem_support_bind_iff ..).1 ha
    exact ⟨(PMF.mem_support_bind_iff ..).2 ⟨b, hb, (ih b (u b hb) a ha).1⟩, (ih b (u b hb) a ha).2⟩
  | ask z k ih =>
    intro a ha
    have k' := ih _ ((u.2 (τ z)).resolve_left (n z)) a ha
    exact ⟨mem_bind (p := r z) (a := τ z) (by rw [h z u.1]; exact (PMF.mem_support_pure_iff ..).2 rfl) k'.1, k'.2⟩
end
variable {G : Setting} {T : Signer G} (C : Coding T) (τ : (z : Ora T) → z.Ans)
def table : (z : Spot ⊕ Hash) → With (Hash.Ans C.L) z
  | .inl _ => (0 : Stream) | .inr (.o y) => C.fill (C.sort y) (τ (C.sort y)) 0 | .inr (.a _) => (0 : Mat)
def route (z : Ora T) := (C.text z).via (bytes C)
theorem rej_zero : intt (rej 0) = 0 := by
  have : rej 0 = 0 := funext fun k => by
    have : ∀ j, triple 0 j = 0 := fun j => by simp [triple, byte]
    simp only [rej_form]; cases (taken 0)[k.val]? <;> simp [this]
  rw [this]; funext j; simp [intt_form]
variable {C τ}
theorem good_read (s : C.Sound) (hA : ∀ rho, τ (.a rho) = 0) (z : Ora T) (h : Good C z) :
    fixed (table C τ) (route C z) = .pure (τ z) := by
  have k (z : Ora T) (n : ∀ rho, z ≠ .a rho) (h : Good C z) : C.reading (stream (table C τ (.inr (.o (C.code z))))) z = τ z := by
    obtain ⟨rho, e⟩ | e := h
    · exact (n rho e).elim
    · show C.reading (stream (C.fill (C.sort (C.code z)) (τ (C.sort (C.code z))) 0)) z = τ z
      rw [e]; exact s.fill z _ _ n
  cases z with
  | a rho =>
    have one {n : ℕ} {β : Type} (f : Fin n → Prog (Spot ⊕ Hash) (With (Hash.Ans C.L)) β) (v : Fin n → β)
        (e : ∀ i, fixed (table C τ) (f i) = .pure (v i)) : fixed (table C τ) (each n f) = .pure v := by
      induction n with
      | zero => exact congrArg PMF.pure (funext fun i => i.elim0)
      | succ n ih =>
        simp only [each, Rime.Live.fixed_bind, e, ih _ _ fun i => e i.succ, PMF.pure_bind]
        exact congrArg PMF.pure (funext fun i => i.cases rfl fun _ => rfl)
    refine (Rime.Live.fixed_bind _ (expandA shake rho) _).trans ?_
    have z (p : Spot) : fixed (table C τ) ((fun x => intt (rej x)) <$> shake p) = .pure 0 := congrArg PMF.pure rej_zero
    rw [hA, expandA, one _ 0 fun r => one _ 0 fun s => z _, PMF.pure_bind]; rfl
  | h x => exact congrArg PMF.pure (k (.h x) nofun h)
  | s x => exact congrArg PMF.pure (k (.s x) nofun h)
  | f y => exact congrArg PMF.pure (k (.f y) nofun h)
theorem mem_both {α : Type} {p : X T α} {a} (h : a ∈ (fixed (table C τ) (p.via (route C))).support) :
    a ∈ (fixed (onGame (table C τ)) (lower ((raise (lower (p.via C.text))).via (bytes C)))).support := by
  rw [fixed_lower, raise_lower, Whole.via_twice]; exact h
theorem free_before {s l s'} (go : Goes τ answer s l s') (h : ¬ Marked s') : ¬ Marked s := by
  induction go with
  | nil => exact h
  | @cons s _ _ x _ _ m _ ih => exact fun ⟨a, ha, e⟩ => ih h ⟨a, leaves_at τ (marked_stays x s) _ m ha, e⟩
variable (whole : Bool) (S : C.Sound) (hA : ∀ rho, τ (.a rho) = 0) (hR : ∀ z, ¬ Rare z (τ z)) {e : Last T} {Inv} (O : Orderly C e Inv)
include S hA hR O
theorem goes_both {s l s'} (go : Goes τ answer s l s') (ok) (h : ¬ Marked s') (i : Inv s) :
    Goes (onGame (table C τ)) (both C whole e).host s (sent C l ok) s' ∧ Inv s' := by
  induction go with
  | nil s => exact ⟨.nil s, i⟩
  | @cons s s₁ _ x r l m go ih =>
    have k := proper_carry (good_read S hA) hR (O.host x s (ok ⟨x, r⟩ List.mem_cons_self) i) _ m
    have t := ih (fun y hy => ok y (List.mem_cons_of_mem _ hy)) h (k.2.resolve_right (free_before go h))
    exact ⟨.cons (mem_both k.1) t.1, t.2⟩
omit S hA hR O in
theorem table_mem : ∀ z, table C τ z ∈ ((both C whole e).ν z).support := fun
  | .inl _ | .inr (.o _) | .inr (.a _) => PMF.mem_support_uniformOfFintype _
theorem plays_both {y s l} (h₀ : y ∈ (fixed τ (raise ((game T .weak).first ()))).support) (go : Goes τ answer y.2 l s) (ok)
    (h : ¬ Marked s) : Rime.Live.Plays (both C whole e) (sent C l ok) :=
  have a := proper_carry (good_read S hA) hR O.first _ h₀
  plays_of _ _ (table_mem whole) (mem_both a.1) (goes_both whole S hA hR O go ok h a.2).1
omit S hA hR O in
variable (C) in
def foe (l : Play (Call.Reply (T := T))) (ok : ∀ x ∈ l, C.Fair x.1) (f : Forgery G) :
    Quantum.Attacker (Party G → Option G.W.identity.VK) (Ask (Bare C)) (Ask.Reply Whole.Ask.Reply) (Forgery G) :=
  layered (.x (0, 0, 0)) ((fun _ => f) <$> script (sent C l ok))
omit S hA hR O in
theorem foe_shadow (l ok f i) : (foe C l ok f).shadow i =
    (fun _ => f) <$> script (⟨.x (0, 0, 0), (0 : Stream)⟩ :: sent C l ok) :=
  (layered_shadow _ _ i).trans (congrArg _ (funext fun _ => (Bound.map_map _ (fun _ => f) _).symm))
omit S hA hR O in
theorem foe_caps (l ok f) : (foe C l ok f).Caps (hashes C) 1 1 1 l.length ∧
    (∀ i, Law.Calls (hashes C) ((foe C l ok f).shadow i) (l.length + 1)) ∧ Sends (hashes C) (foe C l ok f).shadow (l.length + 1) := by
  have n : (sent C l ok).length = l.length := List.length_pmap
  exact ⟨⟨mass_one, fun _ => ⟨fun _ => ⟨rfl, one_pos, fun _ => trivial⟩, le_rfl, le_rfl, after_caps _ _ (n ▸ script_calls _ f _)⟩⟩,
    fun i => foe_shadow l ok f i ▸ n ▸ script_calls _ f _, fun i => foe_shadow l ok f i ▸ n ▸ script_calls _ f _⟩
theorem foe_wins {y s l f} (h₀ : y ∈ (fixed τ (raise ((game T .weak).first ()))).support) (go : Goes τ answer y.2 l s) (ok)
    (h : ¬ Marked s) (hf : ¬ Half f.recoveryData.publicValues.rho) (h₁ : true ∈ (fixed τ (raise (e f s))).support) :
    0 < (both C whole e).chance (foe C l ok f).shadow := by
  have a := proper_carry (good_read S hA) hR O.first _ h₀
  have b := goes_both whole S hA hR O go ok h a.2
  have c := proper_carry (good_read S hA) hR (O.last f s b.2 hf) _ h₁
  rw [funext (foe_shadow l ok f)]
  have g : Goes (onGame (table C τ)) (both C whole e).host y.2 (⟨.x (0, 0, 0), (0 : Stream)⟩ :: sent C l ok) s :=
    Goes.cons (h := (both C whole e).host) (x := Ask.x (ok := Bare C) (0, 0, 0)) (r := (0 : Stream)) (s' := y.2)
      (mem_pure (onGame (table C τ)) ((0 : Stream), y.2)) b.1
  exact wins_by _ _ (table_mem whole) f (mem_both a.1) g (mem_both c.1)
omit S hA hR O
theorem raise_mem {Z α : Type} {V : Z → Type} {g : (z : Z) → V z} {p : Prog (Empty ⊕ Z) (Two Nothing V) α} {a}
    (h : a ∈ (fixed (onGame g) p).support) : a ∈ (fixed g (raise p)).support := by
  rw [← fixed_lower, lower_raise]; exact h
theorem zero_plain : (¬ Half 0) ∧ ¬ Headed (B.bytes (0 : Out)) := by unfold Half Headed; decide +kernel
def wire (y : Live.Toy) (suite : Fin 256) (pre : String) : Wire y.G :=
  ⟨suite, pre, fun x => x.bytes ++ .replicate 2560 0, fun _ => .replicate 1568 0, fun x => x.bytes ++ .replicate 1536 0, none⟩
theorem wired (y : Live.Toy) (suite pre) : Wired (wire y suite pre) suite pre :=
  have i (k) : Injective fun x : Key => x.bytes ++ List.replicate k (0 : Fin 256) := fun _ _ e => bytes_inj.1 (List.append_cancel_right e)
  have l (k) (x : Key) : (x.bytes ++ List.replicate k (0 : Fin 256)).length = 32 + k := by simp
  ⟨⟨i _, fun _ _ _ => rfl, i _, l 2560, fun _ => List.length_replicate⟩, l 1536, rfl, rfl⟩
end Rime.Mldsa87.Wide.Carry
