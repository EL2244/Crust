import Common.Hops.Proof.On
import Common.Hops.Proof.Table
import Rime.Proof.Adaptive.Event
import Rime.Proof.Adaptive.NarrowSpec
import Rime.Proof.Game.Face
import Rime.Proof.Game.MovePass
open Common.Hop
noncomputable section
namespace Rime.Model.Adaptive.Narrow
open Classical Finset Function Shared.Games Shared.GamesRime Common
variable {ρ : Row} {W : World ρ.n} {α β γ δ : Type}

theorem map_map {Q : Type} {R : Q → Type} (f : γ → δ) (g : β → γ) (p : Prog Q R β) : f <$> (g <$> p) = (fun a => f (g a)) <$> p :=
  Law.bind_assoc ..
theorem map_self {Q : Type} {R : Q → Type} (p : Prog Q R β) : (fun a => a) <$> p = p := id_map p
theorem via_each {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} (g : (x : Q) → Prog Q' R' (R x)) {n : ℕ} (p : Fin n → Prog Q R β) :
    (each n p).via g = each n fun i => (p i).via g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [each, Hop.via_bind, ih]; rfl

theorem judged_route (Φ Φ' : Face (signer ρ W)) (r : (z : Φ.Z) → Prog Φ'.Z Φ'.V (Φ.V z))
    (keep : ∀ p : Prog Φ.Z Φ.V Bool, lazy Φ'.ν (p.via r) (fun _ => none) = lazy Φ.ν p fun _ => none)
    (text : ∀ z, (Φ.text z).via r = Φ'.text z) (e : Φ.O → Φ'.O) (back : (o : Φ.O) → Φ'.Rep (e o) → Φ.Rep o)
    (shown : ∀ o, (Φ.shown o).via r = back o <$> Φ'.shown (e o)) (x : Tests) (E) (A : Player Φ (Output ρ W)) :
    (judged Φ x E).chance A = (judged Φ' x E).chance (seenBy e back A) := by
  have code {β : Type} (p : X (signer ρ W) β) : (p.via Φ.text).via r = p.via Φ'.text :=
    (Small.via_via ..).trans (congrArg (p.via ·) (funext text))
  have step : (fun y s => (host Φ x y s).via r) =
      fun y s => (fun a => (seenBack e back y a.1, a.2)) <$> host Φ' x (seenCall e y) s := by
    funext y s
    rcases y with o | y
    · show (((·, s) <$> Φ.shown o)).via r = (fun a => (back o a.1, a.2)) <$> ((·, s) <$> Φ'.shown (e o))
      rw [Hop.via_map, shown, map_map, map_map]
    · exact (code _).trans (Small.map_same _).symm
  unfold judged
  rw [← on_via r keep, chance_on, chance_on, step, code]
  simp only [play, seenBy, Small.serve_renamed, code]

theorem seenBy_self {O : Type} {Rep : O → Type} (A : Keys ρ W → Prog (O ⊕ Act ρ W) (Two Rep Act.Reply) α) :
    seenBy id (fun _ r => r) A = A := funext fun vk => by
  have e : (fun y : O ⊕ Act ρ W => (.ask (seenCall id y) fun r => .ret (seenBack (Rep := Rep) id (fun _ r => r) y r) :
      Prog (O ⊕ Act ρ W) (Two Rep Act.Reply) (Two Rep Act.Reply y))) = call := funext fun | .inl _ => rfl | .inr _ => rfl
  exact (congrArg ((A vk).via ·) e).trans (Small.via_call (A vk))

variable (C : Whole.Coding (signer ρ W))
theorem shown_whole (o : Whole.Hash) : (bytes C true).shown o = call o := by
  rcases o with y | rho
  · exact map_self (call (Whole.Hash.o y) : Prog _ (Whole.Hash.Ans C.L) _)
  · rfl
theorem whole_eq (x : Tests) (E) (A : Player (bytes C false) (Output ρ W)) :
    (judged (bytes C false) x E).chance A = (judged (bytes C true) x E).chance (wholeOf C A) :=
  judged_route (bytes C false) (bytes C true) (fun z => call z) (fun p => congrArg (lazy _ · _) (Small.via_call p))
    (fun z => Small.via_call (C.text z)) id (maskWhole C) (fun | .o _ => rfl | .a _ => rfl) x E A

theorem spot_inj : Injective Shake.spot := by
  rintro ⟨a, r, s⟩ ⟨a', r', s'⟩ e
  obtain ⟨u, v⟩ := List.append_inj e (by simp [B.bytes])
  have h : a = a' := List.ofFn_injective u
  simp only [List.cons.injEq, and_true, Fin.ext_iff, Fin.val_ofNat] at v
  have := r.2; have := r'.2; have := s.2; have := s'.2
  subst h
  refine Prod.ext rfl (Prod.ext (Fin.ext ?_) (Fin.ext ?_)) <;> dsimp only <;> omega
abbrev Mid (L : ℕ) : Wide.Spot ⊕ Bytes → Type := Two (fun _ => Wide.Stream) fun _ => B L
def midReads (L : ℕ) : (z : Whole.Hash) → Prog (Wide.Spot ⊕ Bytes) (Mid L) (z.Ans L)
  | .o y => .ask (.inr y) .ret | .a rho => Wide.expandA (fun p => .ask (.inl p) .ret) rho
def mid : Face (signer ρ W) :=
  ⟨Wide.Spot ⊕ Bytes, Mid C.L, laws (fun _ => unif Wide.Stream) fun _ => unif (B C.L), Wide.Spot ⊕ Bytes, Mid C.L,
    fun | .inl p => call (Sum.inl p) | .inr y => Whole.shown C false y <$> call (Sum.inr y), fun z => (C.text z).via (midReads C.L)⟩
def toBoth : Wide.Spot ⊕ Bytes → Wide.Spot ⊕ Whole.Hash | .inl p => .inl p | .inr y => .inr (.o y)
def fromBoth (L : ℕ) : (z : Wide.Spot ⊕ Bytes) → Wide.With (Whole.Hash.Ans L) (toBoth z) → Mid L z | .inl _, r => r | .inr _, r => r
def fromFull (L : ℕ) : (z : Wide.Spot ⊕ Bytes) → Shake.Ans L (toFull z) → Mid L z | .inl _, r => r | .inr _, r => r
theorem toBoth_inj : Injective toBoth := by rintro (a | a) (b | b) h <;> simp_all [toBoth]
theorem toFull_inj : Injective toFull := by
  rintro (a | a) (b | b) h <;> simp only [toFull, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at h ⊢
  exacts [spot_inj h, h]
theorem reads_both (z : Whole.Hash) :
    (midReads C.L z).via (fun z => fromBoth C.L z <$> call (toBoth z)) = Wide.bytes C z := by
  rcases z with y | rho
  · rfl
  · simp only [midReads, Wide.bytes, Wide.expandA, via_each, Hop.via_map]; rfl
theorem reads_full (z : Whole.Hash) :
    (midReads C.L z).via (fun z => fromFull C.L z <$> call (toFull z)) = Shake.reads C.L z := by
  rcases z with y | rho
  · rfl
  · simp only [midReads, Shake.reads, Wide.expandA, via_each, Hop.via_map]; rfl
theorem mid_both (x : Tests) (E) (A : Player (both C) (Output ρ W)) :
    (judged (mid C) x E).chance A = (judged (both C) x E).chance A :=
  (judged_route (mid C) (both C) (fun z => fromBoth C.L z <$> call (toBoth z))
    (fun p => Moment.tables.1 _ _ _ (Mid C.L) (Wide.With (Whole.Hash.Ans C.L)) _ _ toBoth (fromBoth C.L) p toBoth_inj
      (by rintro (_ | _) <;> exact PMF.map_id _))
    (fun z => (Small.via_via ..).trans (congrArg ((C.text z).via ·) (funext (reads_both C)))) id (fun _ r => r)
    (fun | .inl _ => rfl | .inr _ => rfl) x E A).trans (congrArg _ (seenBy_self A))
theorem mid_full (x : Tests) (E) (A : Player (both C) (Output ρ W)) :
    (judged (mid C) x E).chance A = (judged (Shake.full C) x E).chance (fullOf C A) :=
  judged_route (mid C) (Shake.full C) (fun z => fromFull C.L z <$> call (toFull z))
    (fun p => Moment.tables.1 _ _ _ (Mid C.L) (Shake.Ans C.L) _ _ toFull (fromFull C.L) p toFull_inj
      (by rintro (_ | _) <;> exact PMF.map_id _))
    (fun z => (Small.via_via ..).trans (congrArg ((C.text z).via ·) (funext (reads_full C)))) toFull (maskFull C)
    (fun | .inl _ => rfl | .inr _ => rfl) x E A
theorem full_eq (x : Tests) (E) (A : Player (both C) (Output ρ W)) :
    (judged (both C) x E).chance A = (judged (Shake.full C) x E).chance (fullOf C A) :=
  (mid_both C x E A).symm.trans (mid_full C x E A)

theorem calls_named {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} (e : Q → Q') (back : (x : Q) → R' (e x) → R x)
    {o : Q → Bool} {o' : Q' → Bool} (same : ∀ x, o' (e x) = o x) (p : Prog Q R α) :
    ∀ n, Law.Calls o p n → Law.Calls o' (p.via fun x => .ask (e x) fun r => .ret (back x r)) n := by
  induction p with
  | ret x => exact fun _ _ => trivial
  | draw l k ih => exact fun n c y hy => ih y n (c y hy)
  | ask x k ih =>
    intro n c
    show (o' (e x)).toNat ≤ n ∧ ∀ r, Law.Calls _ _ (n - (o' (e x)).toNat)
    rw [same]; exact ⟨c.1, fun r => ih _ _ (c.2 _)⟩
theorem keeps {O O' : Type} {Rep : O → Type} {Rep' : O' → Type} (e : O → O') (back : (o : O) → Rep' (e o) → Rep o)
    (A : Keys ρ W → Prog (O ⊕ Act ρ W) (Two Rep Act.Reply) α) : Keeps A (seenBy e back A) := by
  have same (y : O ⊕ Act ρ W) : (seenCall e y).isLeft = y.isLeft := by cases y <;> rfl
  have named : seenBy e back A = Moves.named (seenCall e) (seenBack e back) id A := funext fun vk => (id_map _).symm
  exact ⟨fun v hv => named ▸ Moves.named_bounds _ _ _ same A v hv, fun N hN => named ▸ Moves.named_sends _ _ _ same A N hN,
    fun q hq i => calls_named _ _ same (A i) q (hq i)⟩
theorem passes : Passes := fun _ _ C _ => ⟨keeps _ (maskWhole C), keeps _ (maskFull C)⟩

theorem bytes_runs (z : Ora (signer ρ W)) : (C.text z).via (bytes C true).shown = (bytes C true).text z :=
  (congrArg ((C.text z).via ·) (funext (shown_whole C))).trans (Small.via_call _)
theorem full_runs (z : Ora (signer ρ W)) : (Shake.text C z).via (Shake.full C).shown = (Shake.full C).text z :=
  Small.via_call _
theorem bytes_steady (whole : Bool) : (bytes C whole).Steady :=
  ⟨Small.hash_countable _, by rintro (_ | _) <;> exact fun _ => trivial, Small.text_drawless C⟩
theorem full_steady : (Shake.full C).Steady := by
  refine ⟨?_, fun _ _ => trivial, fun z => Small.drawless_via (Small.text_drawless C z) ?_⟩
  · rintro (_ | _)
    exacts [inferInstanceAs (Countable Wide.Stream), inferInstanceAs (Countable (B C.L))]
  · rintro (_ | _)
    exacts [fun _ => trivial, Small.drawless_each fun _ => Small.drawless_each fun _ _ => trivial]
end Rime.Model.Adaptive.Narrow
