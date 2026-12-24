import Pingo.Game.Wire.Support

/-! # Pingo: records with no clash

With no clash and no input minted twice, a digest has one input, and this input was given before each call that holds the digest. -/
noncomputable section
namespace Pingo.Game
open Classical Finset Function
open Common Common.Threshold Coin Relation
variable {Γ : Family}
namespace Rec
variable {L L' : Rec Γ} {z : Ora Γ} {a a' : z.Ans} {p p' : Point Γ} {d tr pid pid' : Dig} {Y Y' : Layout Γ}
  {m m' : Place Γ → Roots Γ} {e e' : Σ c : Cal Γ, c.Ans}

/-! ## Longer records -/
theorem Has.mono (h : L.Has z a) (s : L <:+ L') : L'.Has z a := s.subset h
theorem Gave.mono (h : L.Gave p d) (s : L <:+ L') : L'.Gave p d := s.subset h
theorem Turned.mono (h : L.Turned tr pid Y m) (s : L <:+ L') : L'.Turned tr pid Y m :=
  let ⟨_, _, _, _, _, u, v, w⟩ := h; ⟨_, _, _, _, _, u.mono s, v.mono s, w.mono s⟩
theorem Climbs.mono {b i n x l r} (h : L.Climbs pid b i n x l r) (s : L <:+ L') : L'.Climbs pid b i n x l r := by
  induction l generalizing n x with
  | nil => exact h
  | cons y l ih => exact let ⟨d, u, v⟩ := h; ⟨d, u.mono s, ih v⟩
theorem Opens.mono {b k j v} (h : L.Opens Y m pid b k j v) (s : L <:+ L') : L'.Opens Y m pid b k j v :=
  let ⟨_, _, _, _, u, e, e', w⟩ := h; ⟨_, _, _, _, u.mono s, e, e', w.mono s⟩
theorem Digests.mono {key msg mu} (h : Digests key L msg mu) (s : L <:+ L') : Digests key L' msg mu :=
  let ⟨_, _, u, v, e⟩ := h; ⟨_, _, s.subset u, s.subset v, e⟩
theorem calls_mono (s : L <:+ L') : L.calls ⊆ L'.calls := (s.sublist.filterMap _).subset
theorem Reads.mono {v q x} (h : L.Reads Y v q x) (s : L <:+ L') : L'.Reads Y v q x :=
  let ⟨_, _, _, _, _, _, _, _, _, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, c₁, c₂, c₃⟩ := h
  ⟨_, _, _, _, _, _, _, _, _, h₁.mono s, h₂.mono s, h₃, h₄, h₅, h₆, h₇.mono s, s.subset h₈, h₉,
    calls_mono s c₁, fun l => calls_mono s (c₂ l), calls_mono s c₃⟩
theorem Later.mono {P} (h : L.Later P) (s : L <:+ L') : L'.Later P := fun _ s' => h _ (s.trans s')
theorem Clash.mono (h : L.Clash) (s : L <:+ L') : L'.Clash := let ⟨A, e, d, u, v⟩ := h; ⟨A, e, d, u.trans s, v⟩
theorem Flaw.mono {C T} (h : L.Flaw C T) (s : L <:+ L') : L'.Flaw C T := by
  rcases h with h | ⟨A, x, u, v⟩ | ⟨y, y', a, a', n, u, v, e⟩ | ⟨l, h, v, a, u, e⟩ | ⟨Y, vw, v, γ, item, u, w, e⟩
  exacts [.inl (h.mono s), .inr (.inl ⟨A, x, u.trans s, v⟩), .inr (.inr (.inl ⟨y, y', a, a', n, s.subset u, s.subset v, e⟩)),
    .inr (.inr (.inr (.inl ⟨l, h, v, a, u.mono s, e⟩))), .inr (.inr (.inr (.inr ⟨Y, vw, v, γ, item, u.mono s, fun p => (w p).mono s, e⟩)))]
@[simp] theorem has_mint {z' : Ora Γ} {b : z'.Ans} : Has (⟨.mint z', b⟩ :: L) z a ↔ (∃ h : z = z', h ▸ a = b) ∨ L.Has z a := by
  simp only [Has, List.mem_cons, Sigma.mk.injEq, Cal.mint.injEq]
  refine or_congr_left ⟨fun ⟨h, h'⟩ => ?_, fun ⟨h, h'⟩ => ?_⟩ <;> subst h
  exacts [⟨rfl, eq_of_heq h'⟩, ⟨rfl, heq_of_eq h'⟩]
theorem has_head : Has (⟨.mint z, a⟩ :: L) z a := List.mem_cons_self
theorem Has.tail (h : L.Has z a) : Has (e :: L) z a := List.mem_cons_of_mem _ h
theorem has_skip (h : ∀ z, e.1 ≠ .mint z) : Has (e :: L) z a ↔ L.Has z a :=
  ⟨fun m => (List.mem_cons.1 m).resolve_left fun q => h z (q ▸ rfl), Has.tail⟩

/-! ## Inputs minted once -/
theorem mem_minted : z ∈ L.minted ↔ ∃ a, L.Has z a := by
  refine List.mem_filterMap.trans ⟨fun ⟨⟨c, b⟩, m, h⟩ => ?_, fun ⟨a, h⟩ => ⟨_, h, rfl⟩⟩
  cases c <;> cases h; exact ⟨b, m⟩
theorem once_mint : Once (⟨.mint z, a⟩ :: L) ↔ (∀ b, ¬ L.Has z b) ∧ L.Once := by
  show (z :: L.minted).Nodup ↔ _
  rw [List.nodup_cons, mem_minted, not_exists]; rfl
theorem once_skip (h : ∀ z, e.1 ≠ .mint z) : Once (e :: L) ↔ L.Once := by
  obtain ⟨c, b⟩ := e; cases c <;> first | rfl | exact (h _ rfl).elim
theorem Once.new (o : L'.Once) (s : ⟨.mint z, a⟩ :: L <:+ L') : ∀ e ∈ L, e.1 ≠ .mint z := by
  rintro ⟨c, b⟩ m rfl; exact (once_mint.1 (o.tail s)).1 b m
theorem Once.single (o : L.Once) (h : L.Has z a) (h' : L.Has z a') : a = a' := by
  induction L with
  | nil => cases h
  | cons e L ih =>
    rcases List.mem_cons.1 h with rfl | u <;> rcases List.mem_cons.1 h' with v | v
    · cases v; rfl
    · exact ((once_mint.1 o).1 _ v).elim
    · subst v; exact ((once_mint.1 o).1 _ u).elim
    · exact ih (o.tail (List.suffix_cons _ _)) u v

/-! ## Digests -/
/-- A call of the record returned or held the digest. -/
def Saw (L : Rec Γ) (d : Dig) : Prop := ∃ e ∈ L, gives e = some d ∨ d ∈ holds e.1
theorem Saw.mono (h : L.Saw d) (s : L <:+ L') : L'.Saw d := let ⟨e, m, u⟩ := h; ⟨e, s.subset m, u⟩
theorem Gave.saw (h : L.Gave p d) : L.Saw d := ⟨_, h, .inl rfl⟩
theorem Has.saw (h : L.Has z a) (m : d ∈ holds (.mint z)) : L.Saw d := ⟨_, h, .inr m⟩
theorem saw_note {l : List Dig} (h : ⟨.note l, ()⟩ ∈ L) (m : d ∈ l) : L.Saw d := ⟨_, h, .inr m⟩
/-- The digest of a new call was not seen before, and the call does not hold it. -/
theorem not_saw (o : L'.Once) (nc : ¬ L'.Clash) (s : e :: L <:+ L') (h : gives e = some d) : ¬ L.Saw d ∧ d ∉ holds e.1 := by
  obtain ⟨c, b⟩ := e
  cases c with
  | mint z => exact ⟨fun u => nc ⟨L, _, d, s, o.new s, h, .inr u⟩, fun u => nc ⟨L, _, d, s, o.new s, h, .inl u⟩⟩
  | _ => cases h
/-- **The input of a digest was given before each call that holds it.** -/
theorem early (o : L'.Once) (nc : ¬ L'.Clash) (s : L <:+ L') (w : L.Saw d) (m : e ∈ L') (h : gives e = some d) : e ∈ L := by
  obtain ⟨l, rfl⟩ := s
  induction l with
  | nil => exact m
  | cons x l ih =>
    rcases List.mem_cons.1 m with rfl | m
    · exact ((not_saw o nc List.suffix_rfl h).1 (w.mono (List.suffix_append _ _))).elim
    · exact ih (o.tail (List.suffix_cons _ _)) (fun c => nc (c.mono (List.suffix_cons _ _))) m
/-- **One input for a digest.** -/
theorem one_input (o : L.Once) (nc : ¬ L.Clash) (m : e ∈ L) (m' : e' ∈ L) (h : gives e = some d) (h' : gives e' = some d) : e = e' := by
  induction L with
  | nil => cases m
  | cons x L ih =>
    rcases List.mem_cons.1 m with rfl | u <;> rcases List.mem_cons.1 m' with v | v
    · exact v.symm
    · exact ((not_saw o nc List.suffix_rfl h).1 ⟨_, v, .inl h'⟩).elim
    · subst v; exact ((not_saw o nc List.suffix_rfl h').1 ⟨_, u, .inl h⟩).elim
    · exact ih (o.tail (List.suffix_cons _ _)) (fun c => nc (c.mono (List.suffix_cons _ _))) u v
theorem Gave.inj (h : L.Gave p d) (h' : L.Gave p' d) (o : L.Once) (nc : ¬ L.Clash) : p = p' := by
  have := one_input o nc h h' rfl rfl
  cases this; rfl
theorem Gave.early (h : L'.Gave p d) (o : L'.Once) (nc : ¬ L'.Clash) (s : L <:+ L') (w : L.Saw d) : L.Gave p d :=
  Rec.early o nc s w h rfl
theorem view_inj {v v' : View Γ} {γ γ'} (h : L.Has (.view v) (d, γ)) (h' : L.Has (.view v') (d, γ')) (o : L.Once) (nc : ¬ L.Clash) :
    v = v' ∧ γ = γ' := by
  have := one_input o nc h h' rfl rfl
  cases this; exact ⟨rfl, rfl⟩
/-- **One name, layout and list for a digest of the toss.** -/
theorem Turned.inj (h : L.Turned tr pid Y m) (h' : L.Turned tr pid' Y' m') (o : L.Once) (nc : ¬ L.Clash) :
    pid = pid' ∧ Y = Y' ∧ m = m' := by
  obtain ⟨_, _, _, _, _, u, v, w⟩ := h
  obtain ⟨_, _, _, _, _, u', v', w'⟩ := h'
  cases w.inj w' o nc; cases v.inj v' o nc; cases u.inj u' o nc; exact ⟨rfl, rfl, rfl⟩
theorem Turned.early (h : L'.Turned tr pid Y m) (o : L'.Once) (nc : ¬ L'.Clash) (s : L <:+ L') (w : L.Saw tr) : L.Turned tr pid Y m := by
  obtain ⟨_, _, _, _, _, u, v, t⟩ := h
  have t := t.early o nc s w
  have v := v.early o nc s (Has.saw t (by simp [holds]))
  exact ⟨_, _, _, _, _, u.early o nc s (Has.saw v (by simp [holds])), v, t⟩
/-- The list behind a digest of the toss. -/
theorem Turned.list {lst x c a} (h : L.Turned tr pid Y m) (t : L.Gave (.turn lst x c a) tr) (o : L.Once) (nc : ¬ L.Clash) :
    L.Gave (.list pid m) lst := by
  obtain ⟨_, _, _, _, _, _, v, w⟩ := h
  cases w.inj t o nc; exact v
/-- Equal heads of FIPS 204's hash come from equal inputs, so a digest `μ` has one message. -/
theorem Digests.inj {key msg msg' mu} (h : Digests key L msg mu) (h' : Digests key L msg' mu) (na : ¬ L.Alike) : msg = msg' := by
  obtain ⟨o, q, u, v, e⟩ := h
  obtain ⟨o', q', u', v', e'⟩ := h'
  have : take 64 o ++ msg = take 64 o' ++ msg' := by_contra fun n => na ⟨_, _, _, _, n, v, v', e.symm.trans e'⟩
  exact (List.append_inj this (by simp only [take, List.length_take, List.length_ofFn])).2
end Rec
end Pingo.Game
