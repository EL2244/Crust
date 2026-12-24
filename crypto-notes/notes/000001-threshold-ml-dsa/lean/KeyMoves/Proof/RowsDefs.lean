import KeyMoves.Proof.KeyFacts
import KeyMoves.Proof.Courses

/-! # What stands before the coin of a resharing opens, lucky coins and true runs -/
noncomputable section
namespace KeyMoves
open Finset Function Common Classical
variable {T : Sorts} (D : Design T)

/-- A form of the run of role `l` under the name `rid`, after the reply on the deal. -/
def Dealt (tr : List (State T)) (rid : T.Name) (l : Role) (r : Run T) : Prop := ∃ p n, Was tr p n r ∧ 4 ≤ r.step ∧ r.rid = rid ∧ r.me = l
/-- A part of this run, or `d` if the role has not come so far. -/
def dealtPart {X : Type} (tr : List (State T)) (rid : T.Name) (l : Role) (f : Run T → X) (d : X) : X := if h : ∃ r, Dealt tr rid l r then f h.choose else d
/-- The cell under a listed hash. -/
def State.under (st : State T) : Seal T → Cell T
  | .honest salt => (st.bound.lookup salt).getD 0
  | .named _ c => c

variable (T) in
/-- The values that stand before the coin: points of old roles, rows of new roles, and the cells under the listed hashes. -/
structure Stand where
  (old new : Com T) (S S' : Finset ℕ) (mask : ℕ → Cell T) (row : ℕ → List (Cell T)) (named : ℕ → ℕ → Cell T)
namespace Stand
variable (z : Stand T)
/-- The polynomials through the least lines outside `C`. -/
def low (x : T.A) : Cell T := (D.ring z.old).through (least (z.old.f + 1) (z.S \ z.old.bad D)) z.mask x
def grid (x y : T.A) : Cell T := (D.ring z.old).through (least (z.new.f + 1) (z.S' \ z.new.bad D)) (fun j => poly (z.row j) y) x
/-- The cells that are all zero in a good run. -/
def Flaw (y : Cell T) : Prop := let R := D.ring z.old
  (∃ j ∈ z.S' \ z.new.bad D, ∃ u ∈ z.S' \ z.new.bad D, y = poly (z.row j) (R.pt u) - poly (z.row u) (R.pt j)) ∨
  (∃ i ∈ z.S \ z.old.bad D, y = z.mask i - z.low D (R.pt i)) ∨ y = z.grid D 0 0 - z.low D 0
def gap (j u : ℕ) : Cell T := z.named j u - z.grid D ((D.ring z.old).pt j) ((D.ring z.old).pt u)
/-- The coin hides the flaws of a run that is not good, or a false cell of a good run. -/
def Lucky (γ : T.B) : Prop := if ∃ y, z.Flaw D y ∧ y ≠ 0 then ∀ y, z.Flaw D y → (D.ring z.old).Comb γ y = 0 else
  ∃ j ∈ z.new.all, ∃ u ∈ z.new.all, z.gap D j u ≠ 0 ∧ (D.ring z.old).Comb γ (z.gap D j u) = 0
end Stand

/-- Run `n` of `p` waits for the reply to round 3. All roles outside `C` have taken the deal, no old one has sent its share of the coin, and none has disclosed. -/
structure Unopened (st : State T) (tr : List (State T)) (p n : ℕ) (r : Run T) (old new : Com T) : Prop where
  (run : (st.place p).runs n = some r) (step : r.step = 4) (rows : r.Rows old new)
  all : ∀ l ∈ r.cast, r.Good D l → ∃ r', Dealt (st :: tr) r.rid l r'
  first : ∀ q m r', Was (st :: tr) q m r' → r'.rid = r.rid → r'.me.new = false → r'.step < 5
  shut : r.rid ∉ st.past.opened
def standOf (st : State T) (tr : List (State T)) (r : Run T) (old new : Com T) (hash : ℕ → ℕ → Seal T) : Stand T :=
  ⟨old, new, r.sets.1, r.sets.2, fun i => dealtPart (st :: tr) r.rid ⟨false, i⟩ (·.mask) 0, fun j => dealtPart (st :: tr) r.rid ⟨true, j⟩ (·.row) [],
    fun j u => st.under (hash j u)⟩
/-- The coin that the shares of the old roles outside `C` fix. -/
def coinOf (tr : List (State T)) (r : Run T) (old : Com T) : T.B :=
  (D.ring old).through (least (old.f + 1) (r.sets.1 \ old.bad D)) (fun i => dealtPart tr r.rid ⟨false, i⟩ (·.share) 0) 0
/-- The next call is a reply to round 3 in a run whose coin is still closed and will be lucky. -/
def LuckyCall (x : Option (Act T)) (st : State T) (tr : List (State T)) : Prop := ∃ p n hash r old new, x = some (.openCoin p n hash) ∧
  Unopened D st tr p n r old new ∧ (standOf st tr r old new hash).Lucky D (coinOf D (st :: tr) r old)

/-- The run is good, with the polynomials `m` and `M`, and each cell that meets a listed hash and the check is a value of `M`. -/
structure TrueRun (tr : List (State T)) (r₀ : Run T) (old new : Com T) (m : T.A → Cell T) (M : T.A → T.A → Cell T) : Prop where
  (sym : ∀ x y, M x y = M y x) (deg : ∀ x, Deg new.f (M x)) (low : Deg old.f m) (zero : M 0 0 = m 0)
  mask : ∀ i r, Dealt tr r₀.rid ⟨false, i⟩ r → r.mask = m ((D.ring old).pt i)
  row : ∀ j r, Dealt tr r₀.rid ⟨true, j⟩ r → ∀ y, poly r.row y = M ((D.ring old).pt j) y
  hat : ∀ sh : Sheet T, sh.rows = r₀.rows → ∀ a b, sh.hat (D.ring old) a b = (D.ring old).Comb r₀.coin (M ((D.ring old).pt a) ((D.ring old).pt b))
  cells : ∀ sh : Sheet T, sh.seals = r₀.seals → ∀ s ∈ tr, ∀ j u salt c, sh.meets s j u salt c = true →
    (D.ring old).Comb r₀.coin c = (D.ring old).Comb r₀.coin (M ((D.ring old).pt j) ((D.ring old).pt u)) → c = M ((D.ring old).pt j) ((D.ring old).pt u)
def RunsTrue (tr : List (State T)) : Prop := ∀ p n r old new, Was tr p n r → r.Rows old new → 8 ≤ r.step → ∃ m M, TrueRun D tr r old new m M

variable {D} {C : Picks T} {k : ℕ → T.V} {e₁ e₂ e₃ : ℝ} {st : State T} {tr : List (State T)} {rid : T.Name} {l : Role} {r r' : Run T}
theorem Dealt.within {tr'} (a : Dealt tr rid l r) (h : tr ⊆ tr') : Dealt tr' rid l r := let ⟨p, n, w, b⟩ := a; ⟨p, n, w.within h, b⟩
/-- Point, share and row of a role stand from the reply on the deal on. -/
theorem Trace.dealt_same (hH : Injective D.H) (h : Trace D C k tr) (a : Dealt tr rid l r) (b : Dealt tr rid l r') :
    r'.mask = r.mask ∧ r'.share = r.share ∧ r'.row = r.row := by
  obtain ⟨p, n, w, s, e, me⟩ := a; obtain ⟨q, m, w', s', e', me'⟩ := b
  obtain ⟨rfl, rfl⟩ := (h.same_rid hH w w' (by omega) (by omega) (e.trans e'.symm)).2.2.2 (me.trans me'.symm)
  rcases le_total r.step r'.step with c | c
  · exact ((h.grows w w' c).four s).2
  · obtain ⟨-, a, b, c⟩ := (h.grows w' w c).four s'; exact ⟨a.symm, b.symm, c.symm⟩
theorem Trace.dealtPart_eq (hH : Injective D.H) (h : Trace D C k tr) (a : Dealt tr rid l r) :
    (∀ d, dealtPart tr rid l (·.mask) d = r.mask) ∧ (∀ d, dealtPart tr rid l (·.share) d = r.share) ∧ ∀ d, dealtPart tr rid l (·.row) d = r.row := by
  have e : ∃ r, Dealt tr rid l r := ⟨r, a⟩
  obtain ⟨x, y, z⟩ := h.dealt_same hH a e.choose_spec
  simp only [dealtPart, dif_pos e, x, y, z, implies_true, and_self]
/-- One salt binds one cell. -/
theorem Trace.bound_one (hH : Injective D.H) (h : Trace D C k (st :: tr)) {salt c c'} (a : (salt, c) ∈ st.bound) (b : (salt, c') ∈ st.bound) : c = c' := by
  obtain ⟨p, n, r, old, new, u, w, ro, s, me, -, e⟩ := (h.bound_iff hH).1 a
  obtain ⟨p', n', r', old', new', u', w', ro', s', me', -, e'⟩ := (h.bound_iff hH).1 b
  obtain ⟨e₀, rfl⟩ := Prod.mk.inj e; obtain ⟨e₁, rfl⟩ := Prod.mk.inj e'
  obtain ⟨x, y⟩ := Key.prf.inj (e₀.symm.trans e₁)
  obtain rfl := Key.salts.inj x
  obtain ⟨ri, rfl, rfl⟩ := Word.salt.inj (hH y)
  have := (h.seat_of_run w).symm.trans (h.seat_of_run w')
  have same : r'.me = r.me := by
    simp only [Option.some.injEq, Prod.mk.injEq] at this
    generalize r.me = x at *; generalize r'.me = y at *; cases x; cases y; simp_all
  rw [(h.dealt_same hH ⟨p, n, w, s.ge, rfl, rfl⟩ ⟨p, n', w', s'.ge, ri.symm, same⟩).2.2]

theorem Stand.lucky_rare (hD : D.Ok e₁ e₂ e₃) (z : Stand T) (hz : z.new.Ok D) (γ : T.B) : share T.B (fun s => z.Lucky D (γ + s)) ≤ 128 ^ 2 * e₁ := by
  have hR := hD.rings z.old.setting.profile
  have h₁ := hR.errors.1
  refine (share_onto (AddMonoidHom.id T.B) surjective_id γ (z.Lucky D)).le.trans ?_
  unfold Stand.Lucky
  split_ifs with e
  · obtain ⟨y, a, b⟩ := e
    exact ((share_mono fun γ h => h y a).trans (hR.comb_rare h₁ b)).trans (by nlinarith)
  · have := share_exists (z.new.all ×ˢ z.new.all) (fun y γ => z.gap D y.1 y.2 ≠ 0 ∧ (D.ring z.old).Comb γ (z.gap D y.1 y.2) = 0) (e := e₁) fun y _ => by
      by_cases c : z.gap D y.1 y.2 = 0
      · exact (share_false fun _ h => h.1 c).le.trans h₁
      · exact (share_mono fun _ h => h.2).trans (hR.comb_rare h₁ c)
    refine ((share_mono fun γ ⟨j, hj, u, hu, h⟩ => ⟨(j, u), mem_product.2 ⟨hj, hu⟩, h⟩).trans this).trans (mul_le_mul_of_nonneg_right ?_ h₁)
    rw [card_product, Com.card_all, ← sq]
    exact_mod_cast Nat.pow_le_pow_left hz.2.1 2

end KeyMoves
