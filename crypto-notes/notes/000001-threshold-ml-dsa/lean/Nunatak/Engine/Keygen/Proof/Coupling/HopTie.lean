import Nunatak.Engine.Keygen.Proof.Coupling.Claims
/-! # The oracles' table beside the table of points

`Tie T O` relates the table `T` of points to the table `O` of the oracles: a call under no key of an honest pair is the
public point of that call, and a point under a key of an honest pair is the call under the value of that key, and holds
nothing while the key is not drawn. Each call keeps the relation, until a key of an honest pair is hit. -/
noncomputable section
namespace Nunatak.Engine.Keygen.Couple
open Classical Finset Function Common Nunatak.Protocol

variable {G : FieldQ} {κ : Kem} {Yb : Type} {α β : Type}

/-- The table of the oracles. -/
abbrev OTab (G : FieldQ) (κ : Kem) := Tab (Call.Reply (G := G) (κ := κ))
/-- Programs that call the oracles. -/
abbrev OProg (G : FieldQ) (κ : Kem) := Prog (Call G κ) Call.Reply

/-- The name of the key under which a point is answered. -/
def Pt.name : Pt G κ → Option HName
  | .salt k s q _ => some (k, s, .lab (.salt q))
  | .dig k s n _ => some (k, s, n)
  | .macRho k s j _ => some (k, s, .lab (.opening j))
  | .macT k s j _ => some (k, s, .lab (.opening j))
  | _ => none
/-- The call of the oracles for which a point stands, once its key has the value `u`. -/
def Pt.callAt : Pt G κ → Str32 → Call G κ
  | .salt _ _ _ δ, u => .salt u δ
  | .dig _ _ _ x, u => .digest u x
  | .macRho _ _ _ x, u => .macRho u x
  | .macT _ _ _ x, u => .macT u x
  | _, u => .salt u 0
/-- The answer of that call as a value of the point. -/
def Pt.conv : (z : Pt G κ) → (u : Str32) → (z.callAt u).Reply → Option (z.Val Yb)
  | .salt .., _, v => some v
  | .dig .., _, v => some v
  | .macRho .., _, v => some v
  | .macT .., _, v => some v
  | _, _, _ => none
/-- The value of a point that the oracles' table gives under the key `u`. -/
def Pt.read (O : OTab G κ) (z : Pt G κ) (u : Str32) : Option (z.Val Yb) := (O (z.callAt u)).bind (z.conv u)

theorem Pt.key_callAt (z : Pt G κ) (u : Str32) : keyOfCall (z.callAt u) = some u := by cases z <;> rfl
theorem Pt.callAt_inj {z z' : Pt G κ} {n : HName} {u u' : Str32} (h : z.name = some n) (h' : z'.name = some n)
    (e : z.callAt u = z'.callAt u') : z = z' := by
  cases z <;> cases z' <;> simp only [Pt.name, Pt.callAt, reduceCtorEq, Option.some.injEq] at h h' e <;>
    (subst h; simp_all)
theorem Pt.callAt_key {z z' : Pt G κ} {u u' : Str32} (e : z.callAt u = z'.callAt u') : u = u' := by
  have := congrArg keyOfCall e; simpa [Pt.key_callAt] using this

theorem val_mono {T T' : Table G κ Yb} (e : Extends T T') {n : HName} {u : Str32} (h : HName.val n T = some u) :
    HName.val n T' = some u := by
  obtain ⟨k, s, l | ⟨q, δ⟩⟩ := n
  · obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.1 h
    simp [HName.val, e _ _ hv]
  · exact e _ _ h
theorem hit_mono (T T' : Table G κ Yb) (e : Extends T T') (h : HitKey T) : HitKey T' := by
  obtain ⟨n, u, h1, h2⟩ := h
  refine ⟨n, u, val_mono e h1, h2.imp (fun ⟨x, hx, hk⟩ => ⟨x, ?_, hk⟩) fun ⟨n', h, h'⟩ => ⟨n', h, val_mono e h'⟩⟩
  obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 hx; rw [e _ _ hv]; simp
theorem hit_sticky [Fintype Yb] [Nonempty Yb] : Sticky (table (G := G) (κ := κ) (Yb := Yb)) HitKey :=
  sticky_of_extends _ _ hit_mono
theorem val_update {T : Table G κ Yb} {z : Pt G κ} {n : HName} (h : z ≠ HName.pt n) (v : Option (z.Val Yb)) :
    HName.val n (update T z v) = HName.val n T := by
  obtain ⟨k, s, l | ⟨q, δ⟩⟩ := n <;> simp only [HName.val, HName.pt] at h ⊢ <;> rw [update_of_ne (Ne.symm h)]

/-- A call under no drawn key of an honest pair. -/
def Open (T : Table G κ Yb) (x : Call G κ) : Prop := ∀ n u, keyOfCall x = some u → HName.val n T ≠ some u

/-- The table of points and the table of the oracles agree. -/
structure Tie (T : Table G κ Yb) (O : OTab G κ) : Prop where
  off : ∀ x, Open T x → O x = T (.pub x)
  hid : ∀ z n, z.name = some n → T z = (HName.val n T).bind (z.read O)

namespace Tie
variable {T T' : Table G κ Yb} {O O' : OTab G κ}
theorem empty : Tie (fun _ => none : Table G κ Yb) (fun _ => none) :=
  ⟨fun _ _ => rfl, fun z n _ => by obtain ⟨k, s, l | ⟨q, δ⟩⟩ := n <;> rfl⟩

/-- A key drawn since `T` and not hit meets no call that the oracles have answered. -/
theorem fresh (t : Tie T O) (e : Extends T T') (nh : ¬ HitKey T') {n : HName} {u : Str32} (h : HName.val n T = none)
    (h' : HName.val n T' = some u) {y : Call G κ} (hy : keyOfCall y = some u) : O y = none := by
  have ho : Open T y := fun n' u' e1 e2 => by
    obtain rfl : u' = u := by simpa [hy] using e1.symm
    exact nh ⟨n, u', h', Or.inr ⟨n', fun e3 => (by rw [e3, h] at e2; cases e2), val_mono e e2⟩⟩
  rw [t.off y ho]
  by_contra hn
  obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 hn
  exact nh ⟨n, u, h', Or.inl ⟨.pub y, by rw [e _ _ hv]; simp, hy⟩⟩

theorem next (t : Tie T O) (e : Extends T T') (nh : ¬ HitKey T')
    (h1 : ∀ x, Open T' x → O x = T (.pub x) → O' x = T' (.pub x))
    (h2 : ∀ z n u, z.name = some n → HName.val n T' = some u →
      T' z = z.read O' u ∨ (T' z = T z ∧ O' (z.callAt u) = O (z.callAt u)))
    (h3 : ∀ z n, z.name = some n → HName.val n T' = none → T' z = T z) : Tie T' O' := by
  refine ⟨fun x hx => h1 x hx (t.off x fun n u e1 e2 => hx n u e1 (val_mono e e2)), fun z n hn => ?_⟩
  rcases h' : HName.val n T' with _ | u
  · rw [h3 z n hn h', t.hid z n hn]
    rcases h : HName.val n T with _ | u
    · rfl
    · rw [val_mono e h] at h'; cases h'
  rcases h2 z n u hn h' with a | ⟨a, b⟩
  · exact a
  rw [a, t.hid z n hn, Option.bind_some, Pt.read, b]
  rcases h : HName.val n T with _ | u'
  · rw [t.fresh e nh h h' (z.key_callAt u)]; rfl
  · rw [val_mono e h] at h'; cases h'; rfl

/-- A draw at a point that stands for no call. -/
theorem outer (t : Tie T O) {z : Pt G κ} (hz : T z = none) (hn : z.name = none) (hp : ∀ y, z ≠ .pub y) {v : z.Val Yb}
    (nh : ¬ HitKey (update T z (some v))) : Tie (update T z (some v)) O := by
  have ne : ∀ z' n, Pt.name z' = some n → z' ≠ z := fun z' n h e => by rw [e, hn] at h; cases h
  refine t.next (extends_update (Or.inr hz)) nh (fun x _ h => by rw [update_of_ne (hp x).symm, h])
    (fun z' n u h _ => Or.inr ⟨update_of_ne (ne z' n h) _ _, rfl⟩) fun z' n h _ => update_of_ne (ne z' n h) _ _
end Tie

variable [Fintype Yb] [Nonempty Yb] {T : Table G κ Yb} {O : OTab G κ}

/-- Runs over the table of points and over the oracles, coupled until a key of an honest pair is hit. -/
abbrev Hop (Rel : α × Table G κ Yb → β × OTab G κ → Prop) (p : TProg G κ Yb α) (T : Table G κ Yb) (p' : OProg G κ β)
    (O : OTab G κ) : Prop := Until table (ro Call.law) HitKey Rel p T p' O

/-- A call of the oracles against its public point. -/
theorem hop_pub (t : Tie T O) (x : Call G κ) :
    Hop (fun a b => a.1 = b.1 ∧ a.2 (.pub x) = some b.1 ∧ Tie a.2 b.2) (at' (Yb := Yb) (.pub x)) T
      (call (R := Call.Reply) x) O := by
  refine Until.call (x := Pt.pub x) (x' := x) ?_
  by_cases ho : Open T x
  swap
  · simp only [Open, not_forall, not_not] at ho
    obtain ⟨n, u, h1, h2⟩ := ho
    refine Joint.indep _ _ fun a ha _ _ => Or.inl ?_
    have e := seen_extends _ _ ha
    obtain ⟨v, rfl, -⟩ := mem_seen _ _ ha
    exact ⟨n, u, val_mono e h2, Or.inl ⟨.pub x, by simp, h1⟩⟩
  have h := t.off x ho
  rcases e : O x with _ | v
  · rw [e] at h
    rw [table, seen_none _ _ h.symm, ro_none _ e]
    refine Joint.of_map x.law _ _ fun v _ => ?_
    dsimp only [Pt.view]
    by_cases nh : HitKey (update T (.pub x) (some v))
    · exact Or.inl nh
    refine Or.inr ⟨rfl, update_self .., t.next (extends_update (Or.inr h.symm)) nh (fun y _ hy => ?_)
      (fun z n u hn hk => Or.inr ⟨update_of_ne (by rintro rfl; cases hn) _ _, update_of_ne (fun e' => ?_) _ _⟩)
      fun z n hn _ => update_of_ne (by rintro rfl; cases hn) _ _⟩
    · by_cases e' : y = x
      · subst e'; simp
      · rw [update_of_ne e', update_of_ne (by simpa using e'), hy]
    · rw [val_update (by obtain ⟨k, s, l | ⟨q, δ⟩⟩ := n <;> simp [HName.pt])] at hk
      exact ho n u (e' ▸ z.key_callAt u) hk
  · rw [e] at h
    rw [table, seen_some _ _ h.symm, ro_some _ e]
    exact Joint.pure (Or.inr ⟨rfl, h.symm, t⟩)

/-- A call under a key of an honest pair against the point that stands for it. -/
theorem hop_hidden (t : Tie T O) {z : Pt G κ} {n : HName} {u : Str32} (hn : z.name = some n)
    (hk : HName.val n T = some u) (f : (z.callAt u).Reply → z.Val Yb) (hf : ∀ v, z.conv u v = some (f v))
    (hl : (z.callAt u).law.map f = z.law) :
    Hop (fun a b => a.1 = z.view (f b.1) ∧ a.2 z = some (f b.1) ∧ Tie a.2 b.2) (at' z) T
      (call (R := Call.Reply) (z.callAt u)) O := by
  by_cases hd : HitKey T
  · exact Until.dead hit_sticky hd
  refine Until.call ?_
  have h := t.hid z n hn
  rw [hk, Option.bind_some, Pt.read] at h
  rcases e : O (z.callAt u) with _ | v
  · rw [e, Option.bind_none] at h
    rw [table, seen_none _ _ h, ro_none _ e, ← hl, PMF.map_comp]
    refine Joint.of_map (z.callAt u).law _ _ fun v _ => ?_
    dsimp only [Function.comp]
    by_cases nh : HitKey (update T z (some (f v)))
    · exact Or.inl nh
    have ex : Extends T (update T z (some (f v))) := extends_update (Or.inr h)
    refine Or.inr ⟨rfl, update_self .., t.next ex nh (fun y hy e' => ?_) (fun z' n' u' hn' hk' => ?_) fun z' n' hn' hk' => ?_⟩
    · rw [update_of_ne (fun e'' => hy n u (by rw [e'']; exact z.key_callAt u) (val_mono ex hk)),
        update_of_ne (by rintro rfl; cases hn), e']
    · by_cases e' : z' = z
      · subst e'
        obtain rfl : n' = n := by simpa [hn] using hn'.symm
        obtain rfl : u' = u := by simpa [val_mono ex hk] using hk'.symm
        exact Or.inl (by simp [Pt.read, hf])
      · refine Or.inr ⟨update_of_ne e' _ _, update_of_ne (fun e'' => ?_) _ _⟩
        obtain rfl := Pt.callAt_key e''
        by_cases e3 : n' = n
        · subst e3; exact e' (Pt.callAt_inj hn' hn e'')
        · exact nh ⟨n, u', val_mono ex hk, Or.inr ⟨n', e3, hk'⟩⟩
    · refine update_of_ne (fun e' => ?_) _ _
      subst e'
      obtain rfl : n' = n := by simpa [hn] using hn'.symm
      rw [val_mono ex hk] at hk'; cases hk'
  · rw [e, Option.bind_some, hf] at h
    rw [table, seen_some _ _ h, ro_some _ e]
    exact Joint.pure (Or.inr ⟨rfl, h, t⟩)

end Nunatak.Engine.Keygen.Couple
