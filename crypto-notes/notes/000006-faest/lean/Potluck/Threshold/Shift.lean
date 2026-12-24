import Potluck.Threshold.Defs
/-! # What one session shows, and the changes of its coins that nobody can see -/
namespace Faest.Thr.Hid
open Prog hiding pure bind
open Group GF
set_option linter.unusedSectionVars false

section
variable {m k : Nat}
theorem sum_add (f g : Fin k → GF m) : sumOver (fun i => f i + g i) = sumOver f + sumOver g := by
  unfold sumOver
  induction List.finRange k with
  | nil => exact (GF.add_zero _).symm
  | cons a l ih => simp only [List.foldr_cons, ih]; grind
theorem sum_mul (f : Fin k → GF m) (c) : sumOver (fun i => f i * c) = sumOver f * c := by
  unfold sumOver
  induction List.finRange k with
  | nil => exact (GF.zero_mul _).symm
  | cons a l ih => simp only [List.foldr_cons, ih]; grind
theorem sum_zero : sumOver (fun _ : Fin k => (0 : GF m)) = 0 := by
  simpa only [GF.mul_zero] using sum_mul (fun _ : Fin k => (0 : GF m)) 0
theorem sum_single (h : Fin k) (f : Fin k → GF m) : sumOver (fun i => if i = h then f i else 0) = f h := by
  have key (l : List (Fin k)) (hl : l.Nodup) :
      l.foldr (fun i acc => (if i = h then f i else 0) + acc) 0 = if h ∈ l then f h else 0 := by
    induction l with
    | nil => rfl
    | cons a l ih =>
      rw [List.nodup_cons] at hl
      rw [List.foldr_cons, ih hl.2]
      by_cases e : a = h
      · subst e; simp [hl.1, GF.add_zero]
      · simp [e, Ne.symm e, GF.zero_add]
  exact (key _ (List.nodup_finRange k)).trans (ite_eq_left (List.mem_finRange h))
end

variable {G : Group} [IsField G.C.P.lam]

theorem mu_ext {a b : G.C.Mu} (h0 : G.C.mu0 a = G.C.mu0 b) (h1 : G.C.mu1 a = G.C.mu1 b) : a = b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases h : i < G.C.P.lam
  · have := congrArg (fun x : G.K => x.val.getLsbD i) h0
    simpa only [Ctx.mu0, BitVec.getLsbD_extractLsb', h, decide_true, Bool.true_and, Nat.zero_add] using this
  · have := congrArg (fun x : G.K => x.val.getLsbD (i - G.C.P.lam)) h1
    simpa only [Ctx.mu1, BitVec.getLsbD_extractLsb', show i - G.C.P.lam < G.C.P.lam by omega, decide_true, Bool.true_and,
      show G.C.P.lam + (i - G.C.P.lam) = i by omega] using this

abbrev Secret (G : Group) := Vector G.K 7 × G.Nodes
/-- The signers' coins and the box's polynomials. -/
abbrev Cs (G : Group) := (G.Party → Coins G) × Vector G.Ticket (G.t - 1) × Vector G.Nodes (G.t - 1)

def secret (p : G.C.Presig) : Secret G := (p.a, G.nodesOf p)
def hatS (x : Secret G) (c : Cs G) (i : G.Party) := G.plus (G.shareOf (G.ticket x.1 (.ofFn c.1)) c.2.1 i) (c.1 i).s
def hatK (x : Secret G) (c : Cs G) (i : G.Party) := G.plus (G.shareOf x.2 c.2.2 i) (c.1 i).pad
def blobX (sg : List G.Party) (pub : G.C.Pub) (x : Secret G) (c : Cs G) : Blob G := ⟨pub, sg.map (hatS x c), sg.map (hatK x c)⟩

theorem get_ofFn {α : Type} {k} (f : Fin k → α) (i : Fin k) : (Vector.ofFn f)[i] = f i := Vector.getElem_ofFn _
theorem vext {α : Type} {k} {v w : Vector α k} (h : ∀ i : Fin k, v[i] = w[i]) : v = w := Vector.ext fun i hi => h ⟨i, hi⟩

theorem blob_eq (sid) (p : G.C.Presig) (c rs rk) :
    G.blob sid p (Vector.ofFn c) rs rk = blobX sid.signers p.pub (secret p) (c, rs, rk) := by
  simp only [blob, get_ofFn]; rfl

theorem secret_dummy (pub) : secret (G := G) ⟨pub, G.zeros, #[]⟩ = (G.zeros, G.zeros) := by
  refine congrArg _ (Vector.ext fun i hi => ?_)
  simp [zeros, nodesOf]; rfl

/-- Two sessions that have given, or may have given, the same answers. -/
structure Same (cor sg : List G.Party) (op : G.Opened) (x : Secret G) (c : Cs G) (x' : Secret G) (c' : Cs G) : Prop where
  blob : ∀ pub, blobX sg pub x c = blobX sg pub x' c'
  out : ∀ i, ¬(i ∈ sg ∧ i ∉ cor) → c.1 i = c'.1 i
  opened : ∀ mu a σ, op = some (mu, a, σ) → ∀ i, G.eval (c.1 i).s mu = G.eval (c'.1 i).s mu ∧
    G.mac (c.1 i) a mu = G.mac (c'.1 i) a mu ∧ ∀ τ, σ = some τ → G.select (c.1 i).pad τ.ch3 = G.select (c'.1 i).pad τ.ch3

section
variable {k : Nat} (v w D : Vector G.K k) (e : G.K)
theorem plus_nat (i) (h : i < k) : (G.plus v w)[i] = v[i] + w[i] := Vector.getElem_zipWith _
theorem addMul_nat (i) (h : i < k) : (G.addMul v e D)[i] = v[i] + e * D[i] := Vector.getElem_ofFn _
theorem plus_get (i : Fin k) : (G.plus v w)[i] = v[i] + w[i] := plus_nat ..
theorem addMul_get (i : Fin k) : (G.addMul v e D)[i] = v[i] + e * D[i] := addMul_nat ..
theorem plus_zeros : G.plus v G.zeros = v := Vector.ext fun _ _ => by simp [plus, zeros, GF.add_zero]
theorem addMul_zero : G.addMul v 0 D = v := vext fun _ => by rw [addMul_get, GF.zero_mul, GF.add_zero]
theorem cancel {a b c : G.K} (h : a + c = b + c) : a = b := by grind
variable {v w D e}
theorem addMul_inj (h : G.addMul v e D = G.addMul w e D) : v = w :=
  vext fun i => cancel (G := G) (by rw [← addMul_get v D e, ← addMul_get, h])
theorem plus_inj (h : G.plus v D = G.plus w D) : v = w :=
  vext fun i => cancel (G := G) (by rw [← plus_get v D, ← plus_get, h])
end
theorem getD_eq {α : Type} {k} (v : Vector α k) (i d) : v.getD i d = if h : i < k then v[i] else d := by
  rcases v with ⟨v, rfl⟩; rfl

/-- Add the MAC key of `d`. -/
def tweak (d c : Coins G) : Coins G := { c with δ := G.plus c.δ d.δ, β := c.β + d.β }

/-- The MAC, with its key as a function. -/
def macF (β : G.K) (δ : Nat → G.K) (a : Vector G.K 7) (mu : G.C.Mu) : G.K :=
  β + (sumOver fun j : Fin 7 => δ j * a[j]) + δ 7 * G.C.mu0 mu + δ 8 * G.C.mu1 mu
theorem mac_eq (c : Coins G) (δ : Nat → G.K) (h : ∀ i (hi : i < 9), c.δ[i] = δ i) (a mu) : G.mac c a mu = macF c.β δ a mu := by
  unfold Group.mac macF
  rw [h 7, h 8]; congr 4; funext j; exact congrArg (· * _) (h j _)

theorem mac_tweak (d c : Coins G) (a mu) : G.mac (tweak d c) a mu = G.mac c a mu + G.mac d a mu := by
  have g (c : Coins G) (i) (hi : i < 9) : c.δ[i] = c.δ.getD i 0 := by rw [getD_eq, dite_eq_left hi]
  rw [mac_eq c _ (g c), mac_eq d _ (g d), mac_eq (tweak d c) (fun i => c.δ.getD i 0 + d.δ.getD i 0) fun i hi => by
    rw [← g c i hi, ← g d i hi]; exact plus_nat ..]
  clear g
  simp only [macF, GF.add_mul, sum_add, tweak]
  exact (by intros; grind : ∀ a b c d e f g h : G.K, a + b + (c + d) + (e + f) + (g + h) = a + c + e + g + (b + d + f + h)) _ _ _ _ _ _ _ _
theorem tweak_zero (c : Coins G) : tweak G.noCoins c = c := by simp only [tweak, noCoins, plus_zeros, GF.add_zero]
theorem mac_const (e : G.K) (a mu) : G.mac { G.noCoins with β := e } a mu = e := by
  rw [mac_eq _ (fun _ => 0) fun _ _ => Vector.getElem_replicate _]
  simp only [macF, GF.zero_mul, sum_zero, GF.add_zero]
theorem mac_none (a mu) : G.mac G.noCoins a mu = 0 := mac_const 0 a mu

theorem eval_ticket (a) (v : Vector (Coins G) G.n) (mu) : G.eval (G.ticket a v) mu = a ++ v.map (G.mac · a mu) := by
  refine Vector.ext fun i hi => ?_
  rw [Group.eval, Vector.getElem_ofFn]
  dsimp only
  unfold ticket
  rw [Vector.getElem_append_left (show i < 7 + G.n + G.n by omega), Vector.getElem_append_left hi]
  split
  · rw [Vector.getElem_append_left ‹i < 7›, Vector.getElem_append_left ‹i < 7›, GF.add_zero]
  · have z0 : G.C.mu0 0 = 0 := GF.ext (by simp [Ctx.mu0])
    have z1 : G.C.mu1 0 = 0 := GF.ext (by simp [Ctx.mu1])
    simp only [Vector.getElem_append, ‹¬i < 7›, show i + G.n < 7 + G.n + G.n by omega, show ¬i + G.n < 7 + G.n by omega,
      show ¬i + G.n + G.n < 7 + G.n + G.n by omega, dite_true, dite_false, Vector.getElem_map, Nat.add_sub_add_right]
    rw [Group.mac, Group.mac, z0, z1]
    exact (by clear z0 z1; intros; grind : ∀ s a b u v : G.K, s + a * 0 + b * 0 + (u * a + v * b) = s + a * u + b * v) _ _ _ _ _

theorem eval_addMul (s : G.Ticket) (e) {w w' mu} (h : G.eval w' mu = G.eval w mu) :
    G.eval s mu = G.eval (G.addMul s e (G.plus w' w)) mu := by
  refine vext fun i => ?_
  have h : (G.eval w' mu)[i] = (G.eval w mu)[i] := by rw [h]
  unfold Group.eval at h ⊢
  rw [get_ofFn, get_ofFn] at h ⊢
  simp only [addMul_nat, plus_nat]
  split
  · rw [ite_eq_left ‹_›, ite_eq_left ‹_›] at h; rw [cancel h, GF.add_self, GF.mul_zero, GF.add_zero, GF.add_zero]
  · rw [ite_eq_right ‹_›, ite_eq_right ‹_›] at h; exact aux h
where aux {a b c a' b' c' u v s t r e : G.K} (h : a' + (u * b' + v * c') = a + (u * b + v * c)) :
    s + (u * t + v * r) = s + e * (a' + a) + (u * (t + e * (b' + b)) + v * (r + e * (c' + c))) := by grind

/-- `z` are the higher coefficients of `vanishing cor`. -/
structure Van (cor : List G.Party) (z : Fin (G.t - 1) → G.K) : Prop where
  eq : ∀ i, G.vanishing cor i = 1 + sumOver fun d => z d * G.point i ^ (d.val + 1)
  zero : ∀ i ∈ cor, G.vanishing cor i = 0

def bump {k} (z : Fin (G.t - 1) → G.K) (D : Vector G.K k) (r : Vector (Vector G.K k) (G.t - 1)) :=
  Vector.ofFn fun d : Fin (G.t - 1) => G.addMul r[d] (z d) D

theorem bump_inj {k z} {D : Vector G.K k} {r r'} (h : bump z D r = bump z D r') : r = r' :=
  vext fun d => by
    have : (bump z D r)[d] = (bump z D r')[d] := by rw [h]
    rw [bump, bump, get_ofFn, get_ofFn] at this; exact addMul_inj this

theorem share_eq {k cor z} (hz : Van cor z) (w w' s : Vector G.K k) (r i) : G.plus (G.shareOf w r i) s =
    G.plus (G.shareOf w' (bump z (G.plus w' w) r) i) (G.addMul s (G.vanishing cor i) (G.plus w' w)) := by
  refine vext fun c => ?_
  have : (sumOver fun d : Fin (G.t - 1) => (bump z (G.plus w' w) r)[d][c] * G.point i ^ (d.val + 1)) =
      (sumOver fun d : Fin (G.t - 1) => r[d][c] * G.point i ^ (d.val + 1)) +
        (sumOver fun d => z d * G.point i ^ (d.val + 1)) * (w'[c] + w[c]) := by
    rw [← sum_mul, ← sum_add]; refine congrArg _ (funext fun d => ?_)
    rw [bump, get_ofFn, addMul_get, plus_get, GF.add_mul, GF.mul_assoc, GF.mul_assoc, GF.mul_comm (w'[c] + w[c])]
  rw [plus_get, plus_get, addMul_get, plus_get, Group.shareOf, Group.shareOf, get_ofFn, get_ofFn, this, hz.eq]
  exact (by clear this; intros; grind : ∀ w w' r s z : G.K, w + r + s = w' + (r + z * (w' + w)) + (s + (1 + z) * (w' + w))) _ _ _ _ _

theorem ticket_congr (a) {b c : G.Party → Coins G} (h1 : ∀ i, (b i).δ = (c i).δ) (h2 : ∀ i, (b i).β = (c i).β) :
    G.ticket a (.ofFn b) = G.ticket a (.ofFn c) := by
  simp only [ticket, Vector.map_ofFn, Function.comp_def, Group.mac, h1, h2]

def diff (x x' : Secret G) (d c : G.Party → Coins G) : G.Ticket :=
  G.plus (G.ticket x'.1 (.ofFn fun i => tweak (d i) (c i))) (G.ticket x.1 (.ofFn c))

/-- Replace the secret `x` by `x'` and change the MAC keys by `d`, keeping the blob. -/
def move (cor sg : List G.Party) (z : Fin (G.t - 1) → G.K) (x x' : Secret G) (d : G.Party → Coins G) (c : Cs G) : Cs G :=
  (G.absorb cor sg (diff x x' d c.1) (G.plus x'.2 x.2) fun i => tweak (d i) (c.1 i),
    bump z (diff x x' d c.1) c.2.1, bump z (G.plus x'.2 x.2) c.2.2)

variable {cor sg : List G.Party} {z : Fin (G.t - 1) → G.K} {x x' : Secret G} {d : G.Party → Coins G} {op : G.Opened}

theorem mac_move (c i a mu) : G.mac ((move cor sg z x x' d c).1 i) a mu = G.mac (c.1 i) a mu + G.mac (d i) a mu :=
  mac_tweak (d i) (c.1 i) a mu

theorem move_inj (b c : Cs G) (e : move cor sg z x x' d b = move cor sg z x x' d c) : b = c := by
  have hδ (p) : (b.1 p).δ = (c.1 p).δ := plus_inj (congrArg (fun c : Cs G => (c.1 p).δ) e)
  have hβ (p) : (b.1 p).β = (c.1 p).β := cancel (G := G) (c := (d p).β) (congrArg (fun c : Cs G => (c.1 p).β) e)
  have hD : diff x x' d b.1 = diff x x' d c.1 := by
    unfold diff
    rw [ticket_congr x.1 hδ hβ, ticket_congr x'.1 (c := fun i => tweak (d i) (c.1 i))
      (fun i => congrArg (G.plus · _) (hδ i)) fun i => congrArg (· + _) (hβ i)]
  rw [move, move, hD, Prod.mk.injEq, Prod.mk.injEq] at e
  refine Prod.ext (funext fun p => ?_) (Prod.ext (bump_inj e.2.1) (bump_inj e.2.2))
  have := congrFun e.1 p
  simp only [absorb, tweak, Coins.mk.injEq] at this
  show Coins.mk (b.1 p).s (b.1 p).δ (b.1 p).β (b.1 p).pad = _
  rw [addMul_inj this.1, addMul_inj this.2.2.2, hδ, hβ]

theorem select_addMul (s : G.Nodes) (e) {w w' ch} (h : G.select w ch = G.select w' ch) :
    G.select s ch = G.select (G.addMul s e (G.plus w' w)) ch := by
  simp only [select, List.map_inj_left, getD_eq] at h ⊢
  intro α hα
  have := h α hα
  split
  · rename_i hi
    simp only [hi, dite_true] at this
    rw [addMul_nat, plus_nat, this, GF.add_self, GF.mul_zero, GF.add_zero]
  · rfl

theorem same_move (hz : Van cor z) (hd : ∀ i, ¬(i ∈ sg ∧ i ∉ cor) → d i = G.noCoins)
    (ho : ∀ mu a σ, op = some (mu, a, σ) → x.1 = a ∧ x'.1 = a ∧ (∀ i, G.mac (d i) a mu = 0) ∧
      ∀ τ, σ = some τ → G.select x.2 τ.ch3 = G.select x'.2 τ.ch3) (c : Cs G) :
    Same cor sg op x c x' (move cor sg z x x' d c) := by
  refine ⟨fun pub => ?_, fun i hi => ?_, fun mu a σ e i => ?_⟩
  · rw [blobX, blobX, Blob.mk.injEq, List.map_inj_left, List.map_inj_left]
    refine ⟨rfl, fun i hi => ?_, fun i hi => ?_⟩
    · unfold hatS
      rw [ticket_congr x'.1 (b := (move cor sg z x x' d c).1) (c := fun i => tweak (d i) (c.1 i)) (fun _ => rfl) fun _ => rfl]
      simp only [move, absorb, ite_eq_left hi]; exact share_eq hz _ _ _ _ _
    · simp only [hatK, move, absorb, ite_eq_left hi]; exact share_eq hz _ _ _ _ _
  · have : (if i ∈ sg then G.vanishing cor i else 0) = 0 := by
      split
      · exact hz.zero i (Classical.byContradiction fun h => hi ⟨‹_›, h⟩)
      · rfl
    simp only [move, absorb, this, hd i hi, tweak_zero, addMul_zero]
  · obtain ⟨h1, h2, h3, h4⟩ := ho mu a σ e
    refine ⟨eval_addMul _ _ ?_, by rw [mac_move, h3, GF.add_zero], fun τ e => select_addMul _ _ (h4 τ e)⟩
    simp only [eval_ticket, h1, h2, Vector.map_ofFn, Function.comp_def, mac_tweak, h3, GF.add_zero]

theorem move_fst (a nodes) (c : Cs G) : (move cor sg z (G.zeros, G.zeros) (a, nodes) (fun _ => G.noCoins) c).1 =
    G.absorb cor sg (G.plus (G.ticket a (.ofFn c.1)) (G.ticket G.zeros (.ofFn c.1))) nodes c.1 := by
  simp only [move, diff, tweak_zero, plus_zeros]

/-- Two different pairs `(a, μ)` differ in a coordinate that the MAC weighs by its own key. -/
theorem exists_coord {a a' : Vector G.K 7} {mu mu' : G.C.Mu} (h : ¬(mu = mu' ∧ a = a')) :
    ∃ (i : Nat) (f : Vector G.K 7 → G.C.Mu → G.K), f a' mu' ≠ f a mu ∧
      ∀ β e b nu, macF β (fun j => if j = i then e else 0) b nu = β + e * f b nu := by
  have n7 (j : Fin 7) : j.val ≠ 7 := by omega
  have n8 (j : Fin 7) : j.val ≠ 8 := by omega
  by_cases h0 : G.C.mu0 mu' ≠ G.C.mu0 mu
  · exact ⟨7, fun _ => G.C.mu0, h0, by simp [macF, n7, GF.zero_mul, sum_zero, GF.add_zero]⟩
  by_cases h1 : G.C.mu1 mu' ≠ G.C.mu1 mu
  · exact ⟨8, fun _ => G.C.mu1, h1, by simp [macF, n8, GF.zero_mul, sum_zero, GF.add_zero]⟩
  obtain ⟨i, hi⟩ : ∃ i : Fin 7, a'[i] ≠ a[i] := Classical.byContradiction fun n =>
    h ⟨(mu_ext (Classical.not_not.1 h0) (Classical.not_not.1 h1)).symm,
      vext fun i => Classical.byContradiction fun e => n ⟨i, Ne.symm e⟩⟩
  refine ⟨i, fun b _ => b[i], hi, fun β e b nu => ?_⟩
  simp only [macF, ite_eq_right (n7 i).symm, ite_eq_right (n8 i).symm, GF.zero_mul, GF.add_zero, Fin.val_inj]
  rw [← sum_single i fun j => e * b[j]]
  congr 2; funext j; split <;> simp [GF.zero_mul]

/-- An honest MAC key can be changed unseen so that the MAC of any pair but the released one takes any value. -/
theorem exists_forge (hz : Van cor z) {p} (hp : p ∈ sg ∧ p ∉ cor) (x : Secret G) {a mu}
    (ha : ∀ o, op = some o → x.1 = o.2.1 ∧ ¬(mu = o.1 ∧ a = o.2.1)) :
    ∃ Ψ : G.K → Cs G → Cs G, (∀ e b c, Ψ e b = Ψ e c → b = c) ∧ (∀ e c, Same cor sg op x c x (Ψ e c)) ∧
      ∀ c e e', G.mac ((Ψ e c).1 p) a mu = G.mac ((Ψ e' c).1 p) a mu → e = e' := by
  obtain ⟨d, h1, h2⟩ : ∃ d : G.K → Coins G, (∀ o, op = some o → ∀ e, G.mac (d e) o.2.1 o.1 = 0) ∧
      ∀ e e', G.mac (d e) a mu = G.mac (d e') a mu → e = e' := by
    cases op with
    | none => exact ⟨fun e => { G.noCoins with β := e }, nofun, fun e e' h => by rwa [mac_const, mac_const] at h⟩
    | some o =>
      obtain ⟨i, f, hf, hm⟩ := exists_coord (ha o rfl).2
      let d (e : G.K) : Coins G := ⟨G.zeros, .ofFn fun j => if j.val = i then e else 0, e * f o.2.1 o.1, G.zeros⟩
      have m (e b nu) : G.mac (d e) b nu = e * (f o.2.1 o.1 + f b nu) := by
        rw [mac_eq _ (fun j => if j = i then e else 0) fun _ _ => Vector.getElem_ofFn _, hm, GF.mul_add]
      refine ⟨d, fun _ h e => by cases h; rw [m, GF.add_self, GF.mul_zero], fun e e' h => ?_⟩
      rw [m, m] at h; exact GF.mul_right_cancel (fun z => hf (add_eq_zero_iff.1 z)) h
  refine ⟨fun e => move cor sg z x x fun o => if o = p then d e else G.noCoins, fun e => move_inj,
    fun e => same_move hz (fun o ho => ite_eq_right (by rintro rfl; exact ho hp)) fun mu a σ h =>
      ⟨(ha _ h).1, (ha _ h).1, fun o => by split; exact h1 _ h e; exact mac_none _ _, fun _ _ => rfl⟩,
    fun c e e' h => h2 e e' ?_⟩
  rw [mac_move, mac_move, ite_eq_left rfl, ite_eq_left rfl, GF.add_comm, GF.add_comm (G.mac (c.1 p) a mu)] at h
  exact cancel h

def Fits (G : Group) : Prop :=
  ∀ ch3, G.C.admissible ch3 = true → (G.C.revealed (ch3.setWidth _)).length ≤ G.C.P.Topen

theorem grind_adm (H : Query → G.C.Ans) (ch2 a mu) (n c : Nat) {r} (h : val H (G.C.grind' ch2 a mu n c) = some r) :
    G.C.admissible r.1 = true := by
  induction n generalizing c with
  | zero => cases h
  | succ n ih =>
    rw [Ctx.grind', val_bind] at h
    split at h
    · cases h; assumption
    · exact ih _ h

theorem val_finish (H : Query → G.C.Ans) (p mu) : val H (G.C.finish p mu) =
    (val H (G.C.challenge p.pub.ch2 p.a mu)).map fun r =>
      G.C.assemble p.pub p.a mu r.1 r.2 ((G.C.revealed (r.1.setWidth _)).map fun α => p.keys.getD α 0) :=
  val_bind H (G.C.challenge p.pub.ch2 p.a mu) _

theorem select_shown (hadm : Fits G) (H : Query → G.C.Ans) {p mu σ} (h : val H (G.C.finish p mu) = some σ) :
    G.select (G.shownNodes (some σ)) σ.ch3 = G.select (secret p).2 σ.ch3 := by
  rw [val_finish, Option.map_eq_some_iff] at h
  obtain ⟨r, hr, rfl⟩ := h
  have hl := hadm _ (grind_adm H _ _ _ _ _ hr)
  clear hr
  simp only [select, List.map_inj_left, Ctx.assemble, shownNodes, secret, nodesOf]
  intro α hα
  have h1 : α - 1 + 1 = α := by
    simp only [Ctx.revealed, List.mem_filterMap, Option.ite_none_right_eq_some, Option.some.injEq] at hα
    obtain ⟨i, -, -, e⟩ := hα
    omega
  have h2 := List.idxOf_lt_length_of_mem hα
  rw [getD_eq, getD_eq (Vector.ofFn _)]
  split
  · simp only [Vector.getElem_ofFn, h1]
    rw [getD_eq, dite_eq_left (by omega)]
    simp [h2]
  · rfl

end Faest.Thr.Hid
