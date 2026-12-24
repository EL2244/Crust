import Cost.Proof.Each
import Cost.Proof.BytesFn
import Common.Laws
/-! # Draws: laws made from laws, and uniform laws from numbers and bits -/
noncomputable section
set_option linter.unusedVariables false
namespace Cost
open Classical Common Val Function
open Data (code)
open scoped ENNReal
variable {Q α β : Type} {R : Q → Type} {δ : ℝ≥0∞} {J : Port Q R} {E : Library} {v : Val} {r : Rep α} {r' : Rep β} {c c' : Code}
  {n m N a b k : ℕ}

/-! ## Laws made from laws -/
theorem Ex.alike {p p' : Prog Q R α} (h : Alike p p') (e : Ex E δ J v p' r c n)
    (u : Covers p p' := by first | exact .mute _ Silent.out | exact .refl _) : Ex E δ J v p r c n :=
  ⟨.alike ⟨h, u⟩ (.refl _) e.out⟩
theorem alike_map (l : PMF β) (f : β → α) : Alike (sample (l.map f) : Prog Q R α) (f <$> sample l) :=
  (Alike.map l f fun _ _ => .ret _).symm
theorem alike_bind (l : PMF β) (f : β → PMF α) : Alike (sample (l.bind f) : Prog Q R α) (sample l >>= fun x => sample (f x)) :=
  .split l f .ret
theorem alike_each : ∀ (n : ℕ) (f : Fin n → PMF α), Alike (sample (each n f) : Prog Q R _) (each n fun i => sample (f i))
  | 0, _ => .sure _ _
  | n + 1, f => (alike_bind _ _).trans (Alike.bind_right _ fun x =>
      (alike_bind _ _).trans (Alike.bind (alike_each n _) fun _ => .sure _ _))
instance {l : PMF β} {f : β → α} [h : Ex E δ J v (f <$> sample l) r c n] : Ex E δ J v (sample (l.map f)) r c n :=
  h.alike (alike_map l f)
instance {l : PMF β} {f : β → α} [h : Ex E δ J v (f <$> sample l) r c n] : Ex E δ J v (sample (f <$> l)) r c n :=
  h.alike (alike_map l f)
instance {l : PMF β} {f : β → PMF α} [h : Ex E δ J v (sample l >>= fun x => sample (f x)) r c n] :
    Ex E δ J v (sample (l.bind f)) r c n := h.alike (alike_bind l f)
instance {l : PMF β} {f : β → PMF α} [h : Ex E δ J v (sample l >>= fun x => sample (f x)) r c n] :
    Ex E δ J v (sample (l >>= f)) r c n := h.alike (alike_bind l f)
instance {x : α} [h : Ex E δ J v (pure x) r c n] : Ex E δ J v (sample (PMF.pure x)) r c n := h.alike (.sure x _)
instance {x : α} [h : Ex E δ J v (pure x) r c n] : Ex E δ J v (sample (pure x)) r c n := h.alike (.sure x _)
instance {f : Fin k → PMF α} {r : Rep (Fin k → α)} [h : Ex E δ J v (each k fun i => sample (f i)) r c n] :
    Ex E δ J v (sample (each k f)) r c n := h.alike (alike_each k f)
instance {P : Prop} {_ : Decidable P} {l l' : PMF α} [h : Ex E δ J v (if P then sample l else sample l') r c n] :
    Ex E δ J v (sample (if P then l else l')) r c n := by rw [apply_ite sample]; exact h
instance {o : Option β} {l : PMF α} {f : β → PMF α} [h : Ex E δ J v (o.elim (sample l) fun x => sample (f x)) r c n] :
    Ex E δ J v (sample (o.elim l f)) r c n := by cases o <;> exact h

/-- A draw from law j at the input itself. -/
theorem Ex.coded [Data α] {l : PMF α} {j : ℕ} (hl : E.law j v = l.map code) (hr : ∀ x ∈ l.support, r x (code x)) :
    Ex E δ J v (Common.sample l) r (.draw j) (E.fee j v + 1) := ⟨by
  change Sim _ _ _ (.draw l .ret) (.draw (E.law j v) _)
  have e := Sim.drawn (δ := δ) (J := J) (P := fun a (y : Val × ℕ) g => r a y.1 ∧ y.2 + g ≤ E.fee j v + 1) l id code (k := .ret)
    (k' := fun w => .ret (w, E.fee j v + 1)) fun x hx => .ret ⟨hr x hx, le_rfl⟩
  rw [PMF.map_id, ← hl] at e
  exact e⟩

/-! ## Uniform laws -/
theorem unif_bij {_ : Fintype α} {_ : Nonempty α} {_ : Fintype β} {_ : Nonempty β} {e : α → β} (h : Bijective e) :
    (unif α).map e = unif β := by
  ext y
  obtain ⟨x, rfl⟩ := h.2 y
  rw [PMF.map_apply, tsum_eq_single x fun x' hx => if_neg fun e' => hx (h.1 e').symm, if_pos rfl,
    PMF.uniformOfFintype_apply, PMF.uniformOfFintype_apply, Fintype.card_of_bijective h]
instance (priority := 500) {_ : Fintype (Fin k → α)} {_ : Nonempty (Fin k → α)} [Fintype α] [Nonempty α] {r : Rep (Fin k → α)}
    [h : Ex E δ J v (each k fun _ => sample (unif α)) r c n] : Ex E δ J v (sample (unif (Fin k → α))) r c n := by
  have := h.alike (alike_each k fun _ => unif α)
  rw [← unif_pi] at this
  convert this
theorem unif_pair {_ : Fintype (α × β)} {_ : Nonempty (α × β)} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] :
    unif (α × β) = (unif α).bind fun x => (unif β).map (x, ·) := by
  ext ⟨x, y⟩
  rw [PMF.bind_apply, tsum_eq_single x fun x' hx => by simp [PMF.map_apply, hx.symm],
    PMF.map_apply, tsum_eq_single y fun y' hy => by simp [hy.symm], if_pos rfl]
  simp only [PMF.uniformOfFintype_apply]
  rw [← ENNReal.mul_inv (by simp) (by simp), ← Nat.cast_mul, ← Fintype.card_prod]
  congr!
instance {_ : Fintype (α × β)} {_ : Nonempty (α × β)} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] {r : Rep (α × β)}
    [h : Ex E δ J v (sample ((unif α).bind fun x => (unif β).map (x, ·))) r c n] : Ex E δ J v (sample (unif (α × β))) r c n :=
  unif_pair (α := α) (β := β) ▸ h
/-- Law 0 gives a number up to the second part of its input. -/
class Dice (E : Library) : Prop where
  below : ∀ u, E.law 0 u = (unif (Fin (u.snd.nat + 1))).map (fun x => num x.val) ∧ E.fee 0 u = u.snd.size
/-- Law 1 gives a number of as many bits as the second part of its input says. -/
class Flips (E : Library) : Prop where
  bits : ∀ u, E.law 1 u = (unif (Fin (2 ^ u.snd.nat))).map (fun x => num x.val) ∧ E.fee 1 u = u.snd.nat
section
variable [C : Dice E]
theorem law_fin {_ : Fintype (Fin k)} {_ : Nonempty (Fin k)} (key : Val) :
    E.law 0 (pair key (num (k - 1))) = (unif (Fin k)).map code := by
  obtain _ | k := k
  · exact (‹Nonempty (Fin 0)›.some.elim0)
  · rw [(C.below _).1, ← unif_bij (α := Fin (k + 1)) bijective_id, PMF.map_comp]; rfl
theorem law_zmod [NeZero k] {_ : Fintype (ZMod k)} {_ : Nonempty (ZMod k)} (key : Val) :
    E.law 0 (pair key (num (k - 1))) = (unif (ZMod k)).map code := by
  obtain _ | k := k
  · exact absurd rfl (NeZero.ne 0)
  · exact law_fin (k := k + 1) key
/-- A draw from law 0 below the number that c gives. -/
abbrev belowCode (c : Code) : Code := .comp (.draw 0) (.pair (.num 0) (ap .sub c (.num 1)))
theorem Ex.below' [Data α] {l : PMF α} (h : Ev E v k (upto N) c n) (hl : E.law 0 (pair (num 0) (num (k - 1))) = l.map code)
    (hr : ∀ x, r x (code x)) : Ex E δ J v (Common.sample l) r (belowCode c) (n + 2 * wd N + 11) := by
  obtain ⟨_, i, h1, ⟨rfl, h2⟩, h3⟩ := h.out
  have := Nat.size_le_size h2; have := Nat.size_le_size (Nat.sub_le k 1)
  have e : run E (.pair (.num 0) (ap .sub c (.num 1))) v =
      Pure.pure (pair (num 0) (num (k - 1)), Nat.size 0 + 1 + (i + (Nat.size 1 + 1) + 1 + (k.size + Nat.size 1 + 1) + 1) + 1) := by simp only [run, h1]; rfl
  exact ((Ex.coded hl fun x _ => hr x).after e).mono (fun _ _ => id) (by
    simp only [(C.below _).2, Val.snd, Val.size, wd_eq, Nat.size_zero, Nat.size_one]; omega)
instance {_ : Fintype (Fin k)} {_ : Nonempty (Fin k)} [h : Up E v k N c n] :
    Ex E δ J v (sample (unif (Fin k))) (sized (wd N)) (belowCode c) (n + 2 * wd N + 11) :=
  let ⟨_, _, _, ⟨_, e⟩, _⟩ := h.ev.out; Ex.below' h.ev (law_fin _) fun x => size_fin x e
instance [NeZero k] {_ : Fintype (ZMod k)} {_ : Nonempty (ZMod k)} [h : Up E v k N c n] :
    Ex E δ J v (sample (unif (ZMod k))) (sized (wd N)) (belowCode c) (n + 2 * wd N + 11) :=
  let ⟨_, _, _, ⟨_, e⟩, _⟩ := h.ev.out
  Ex.below' h.ev (law_zmod _) fun x => ⟨rfl, (Small.out x).trans (wd_eq N ▸ wd_eq k ▸ Nat.succ_le_succ (Nat.size_le_size e))⟩

end

/-! ## Values read from bits -/
variable [C : Flips E]
/-- d reads each value from one number of k bits. -/
class FromBits (α : Type) (k : outParam ℕ) (d : outParam (ℕ → α)) : Prop where out : Bijective fun x : Fin (2 ^ k) => d x
/-- The value is held as the number from which d reads it. -/
def asBits (k : ℕ) (d : ℕ → α) : Rep α := fun a w => ∃ x < 2 ^ k, w = num x ∧ a = d x
omit C in
theorem reads_fin (e : k = 2 ^ b) [NeZero k] : FromBits (Fin k) b (Fin.ofNat k) := by
  subst e; exact ⟨by convert bijective_id with x; exact Fin.ext (Nat.mod_eq_of_lt x.isLt)⟩
omit C in
theorem reads_zmod (e : k = 2 ^ b) : FromBits (ZMod k) b Nat.cast := by
  subst e
  refine ⟨(Fintype.bijective_iff_injective_and_card _).2 ⟨fun x y h => Fin.ext ?_, by simp⟩⟩
  have := congrArg ZMod.val h
  rwa [ZMod.val_cast_of_lt x.isLt, ZMod.val_cast_of_lt y.isLt] at this
instance : FromBits (Fin 256) 8 (Fin.ofNat 256) := reads_fin (by norm_num)
instance : FromBits (ZMod (2 ^ b)) b Nat.cast := reads_zmod rfl
instance : FromBits (ZMod 512) 9 Nat.cast := reads_zmod (by norm_num)
instance : FromBits (ZMod 2) 1 Nat.cast := reads_zmod (by norm_num)
instance {d : ℕ → α} [h : FromBits α b d] : FromBits (Fin k → α) (b * k) fun x i => d (x / 2 ^ (b * i) % 2 ^ b) := ⟨by
  have e := ((Bijective.comp (Bijective.piMap (f := fun (_ : Fin k) (x : Fin (2 ^ b)) => d x) fun _ => h.out)
    finFunctionFinEquiv.symm.bijective).comp (finCongr (pow_mul 2 b k)).bijective)
  convert e with x i
  simp [Pi.map, finFunctionFinEquiv_symm_apply_val, pow_mul]⟩
instance {d : ℕ → α} {d' : ℕ → β} [h : FromBits α a d] [h' : FromBits β b d'] :
    FromBits (α × β) (b + a) fun x => (d (x % 2 ^ a), d' (x / 2 ^ a)) := ⟨by
  have e := (((h.out.prodMap h'.out).comp Prod.swap_bijective).comp finProdFinEquiv.symm.bijective).comp
    (finCongr (pow_add 2 b a)).bijective
  convert e with x <;> rfl⟩
/-- The law of an own oracle or a draw, read by d. -/
theorem law_bits {_ : Fintype α} {_ : Nonempty α} {d : ℕ → α} [h : FromBits α k d] (key : Val) :
    (E.law 1 (pair key (num k))).map (fun w => d w.nat) = unif α := by
  rw [(C.bits _).1, PMF.map_comp]; exact unif_bij h.out
theorem bits_held {d : ℕ → α} {key w : Val} (h : w ∈ (E.law 1 (pair key (num k))).support) : asBits k d (d w.nat) w := by
  rw [(C.bits _).1] at h
  obtain ⟨x, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 h
  exact ⟨x, x.isLt, rfl, rfl⟩
theorem Ex.bits {_ : Fintype α} {_ : Nonempty α} {d : ℕ → α} [FromBits α k d] (h : Ev E v k (upto N) c n) :
    Ex E δ J v (Common.sample (unif α)) (asBits k d) (.comp (.draw 1) (.pair (.num 0) c)) (n + N + 4) := by
  have H : Ev E v k (fun k u => u = pair (num 0) (num k) ∧ k ≤ N) (.pair (.num 0) c) (1 + n + 1) :=
    ((ev_num 0 1).two h).as fun _ ⟨_, _, e, g, g'⟩ => ⟨by rw [e, g.1, g'.1]; rfl, g'.2⟩
  refine (Ex.drawn (f := N) H (fun w => d w.nat) ?_).mono (fun _ _ => id) (by omega)
  rintro _ ⟨rfl, e⟩
  exact ⟨law_bits _, (C.bits _).2.trans_le e, fun w => bits_held⟩
/-- How bytes are read from bits. -/
abbrev bytesOf (k : ℕ) : ℕ → Fin k → Fin 256 := fun x i => Fin.ofNat 256 (x / 2 ^ (8 * i.val) % 2 ^ 8)
omit C in
theorem body_bytesOf {x : ℕ} (h : x < 2 ^ (8 * k)) : body (List.ofFn (bytesOf k x)) = x := by
  have e : bytesOf k (body (List.ofFn (bytesOf k x))) = bytesOf k x := funext fun i => Fin.ext (by
    rw [Fin.val_ofNat, body_getD, Nat.mod_eq_of_lt (Fin.isLt _)]; simp [List.getD_eq_getElem?_getD])
  have l := body_lt (List.ofFn (bytesOf k x)); rw [List.length_ofFn] at l
  exact congrArg Fin.val ((inferInstance : FromBits (Fin k → Fin 256) _ _).out.1 (a₁ := ⟨_, l⟩) (a₂ := ⟨x, h⟩) e)
omit C in
/-- Bytes held as bits gain the byte on top of their code. y gives the number of bits. -/
theorem Ev.topped {f : Fin k → Fin 256} (h : Ev E v f (asBits (8 * k) (bytesOf k)) c n) (h' : Ev E v (8 * k) (upto N) c' m) :
    Ev E v f (sized (8 * k + 2)) (ap .add c (ap .shl (.num 1) c')) (n + m + 3 * N + wd N + 14) := by
  obtain ⟨_, i, h1, ⟨x, hx, rfl, rfl⟩, h3⟩ := h.out; obtain ⟨_, j, h4, ⟨rfl, h5⟩, h6⟩ := h'.out
  have := Nat.size_le.2 hx; have := Nat.size_le_size h5
  have p : (1 * 2 ^ (8 * k)).size = 8 * k + 1 := by rw [one_mul, Nat.size_pow]
  refine ⟨num (x + 1 * 2 ^ (8 * k)), i + (Nat.size 1 + 1 + j + 1 + (Nat.size 1 + (8 * k).size + 1 + 8 * k) + 1) + 1 +
    (x.size + (1 * 2 ^ (8 * k)).size + 1) + 1, by simp only [run, h1, h4]; rfl, ⟨?_, ?_⟩, by rw [p, wd_eq, Nat.size_one]; omega⟩
  · change _ = num (Cost.pack _); rw [pack_eq, body_bytesOf hx, List.length_ofFn, one_mul]
  · have := Small.out (α := Fin k → Fin 256) (bytesOf k x)
    change (num (Cost.pack _)).size ≤ _ at this
    rwa [pack_eq, body_bytesOf hx, List.length_ofFn, ← one_mul (2 ^ _)] at this
abbrev bytesCode (c : Code) : Code :=
  .comp (.comp (ap .add .snd (ap .shl (.num 1) .fst)) (.pair .id (.comp (.draw 1) (.pair (.num 0) .id)))) (ap .shl c (.num 3))
instance {_ : Fintype (Fin k → Fin 256)} {_ : Nonempty (Fin k → Fin 256)} [h : Up E v k N c n] :
    Ex E δ J v (sample (unif (Fin k → Fin 256))) (sized (8 * k + 2)) (bytesCode c) (n + 32 * N + 2 * wd N + 40) := by
  obtain ⟨_, i, h1, ⟨rfl, h2⟩, h3⟩ := h.ev.out
  have s1 := Nat.size_le_size h2
  have s3 : Nat.size 3 ≤ 2 := by decide
  have s2 : (8 * N).size ≤ N.size + 3 := Nat.size_le.2 (by have := Nat.lt_size_self N; rw [pow_add]; omega)
  have e : run E (ap .shl c (.num 3)) v = pure (num (8 * k), i + (Nat.size 3 + 1) + 1 + (k.size + Nat.size 3 + 1 + 3) + 1) := by
    simp only [run, h1]; rw [mul_comm 8]; rfl
  have K : ∀ u, Ev E (pair (num (8 * k)) u) (8 * k) (upto (8 * N)) .fst 1 := fun u => ⟨_, _, rfl, ⟨rfl, by omega⟩, le_rfl⟩
  have D : Ex E δ J (num (8 * k)) (sample (unif (Fin k → Fin 256))) _ _ _ :=
    Ex.bits (N := 8 * N) (c := .id) (n := 1) ⟨_, _, rfl, ⟨rfl, by omega⟩, le_rfl⟩
  have M := Ex.map (f := id) (s := fun _ => sized (8 * k + 2)) (h := D)
    (h' := fun z => Ev.topped (c := .snd) (n := 1) ⟨_, _, rfl, z.ok, le_rfl⟩ (K z.w))
  refine ((M.after e).alike ?_).mono (fun _ _ => id) (by simp only [wd_eq]; omega)
  exact .refl _
omit C in
/-- Fresh bytes of a fixed length, with the size of the code. -/
theorem bytes_fixed (k : ℕ) : Made (8 * k + 2 * wd k + 64) fun c => ∀ (E : Library) [Flips E] δ (Q : Type) (R : Q → Type) (J : Port Q R) w,
    Ex E δ J w (sample (unif (Fin k → Fin 256))) (sized (8 * k + 2)) c (40 * k + 8 * wd k + 64) :=
  ⟨bytesCode (.num k), fun E _ δ Q R J w => by
    have : Up E w k k (.num k) (wd k) := ⟨_, _, rfl, ⟨rfl, le_rfl⟩, (wd_eq k).ge⟩
    exact Ex.mono inferInstance (fun _ _ => id) (by omega), Sized.out.trans (by
      have : Nat.size 3 = 2 := by decide +kernel
      simp only [wd_eq, Nat.size_zero, Nat.size_one]; omega)⟩
end Cost
