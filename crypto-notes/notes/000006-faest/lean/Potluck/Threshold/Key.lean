import Potluck.Threshold.Defs
import Potluck.Threshold.Lagrange
/-!
Hop 1: the shares of the key are replaced by shares of zero, and the key check becomes exact.

The induction on the forger carries a weight that reads only the corrupt shares and stands for conditioning
on the view so far. Under any such weight `ξ` is still uniform.
-/
namespace Faest
open Prog hiding pure bind
namespace Thr
open Group Shamir
namespace KeyCheck
variable {G : Group} {α β : Type}

abbrev Shares (G : Group) := G.Party → G.Triple

/-- Average over sharings of `k`. -/
def dealt (k : G.K) (f : Shares G → Rat) : Rat := (G.deal k).expect f

theorem dealt_eq (k : G.K) (f : Shares G → Rat) :
    dealt k f = avg fun ξ => avg fun co => f (G.shareOf (triple G k ξ) co) := by
  simp only [dealt, deal_eq, expect_bind, expect_pure, (samples_random _).unif, (((samples_random _).vec _).vec _).unif]

/-- Given the shares of `l`, `U` on a sharing of `k` is on average at most `V` on a sharing of 0, plus `ε`. -/
def Below (k : G.K) (l : List G.Party) (ε : Rat) (U V : Shares G → Rat) : Prop :=
  ∀ w : Shares G → Rat, (∀ a, 0 ≤ w a) → Local l w →
    dealt k (fun a => w a * U a) ≤ dealt 0 fun a => w a * (V a + ε)

variable {k : G.K} {l : List G.Party} {ε : Rat}

theorem Below.mono {l' ε' U V} (h : Below k l' ε' U V) (hl : ∀ i ∈ l, i ∈ l') (he : ε' ≤ ε) : Below k l ε U V :=
  fun w h0 hw => Rat.le_trans (h w h0 fun a b e => hw a b fun i hi => e i (hl i hi))
    (expect_mono _ fun a => Rat.mul_le_mul_of_nonneg_left (Rat.add_le_add_left.2 he) (h0 a))

theorem Below.congr {U V U' V'} (h : Below k l ε U V) (hU : ∀ a, U' a = U a) (hV : ∀ a, V' a = V a) :
    Below k l ε U' V' := by rw [funext hU, funext hV]; exact h

theorem below_avg [Enum β] [Nonempty β] {U V : β → Shares G → Rat} (h : ∀ i, Below k l ε (U i) (V i)) :
    Below k l ε (fun a => avg (U · a)) fun a => avg (V · a) := fun w h0 hw => by
  have := avg_mono fun i => h i w h0 hw
  unfold dealt at this ⊢
  rw [← expect_avg_comm, ← expect_avg_comm] at this
  simpa only [avg_mul_left, avg_add, avg_const] using this

theorem below_ex {H : Query → G.C.Ans} {p : Prog G.C.O β} {U V : β → Shares G → Rat}
    (h : All (fun r => Below k l ε (U r) (V r)) p) :
    Below k l ε (fun a => ex H p (U · a)) fun a => ex H p (V · a) := by
  induction p with
  | pure r => exact h
  | unif n c ih => simp only [ex_unif]; exact below_avg fun i => ih i (h i)
  | query q c ih => exact ih (H q) (h _)

theorem lsum_pick [Enum β] (v : β) (f : β → Rat) : lsum Enum.elems (fun e => ind (e = v) * f e) = f v := by
  rw [lsum_congr (g := fun e => ind (e = v) * f v), lsum_mul_right, lsum_ind_eq_of_nodup Enum.nodup,
    ind_true (Enum.complete v), Rat.one_mul]
  intro e _
  by_cases h : e = v
  · rw [h]
  · rw [ind_false h, Rat.zero_mul, Rat.zero_mul]

/-- Condition on a value that the shares of `l` determine. -/
theorem below_split [Enum β] {g : Shares G → β} (hg : Local l g) {U V : β → Shares G → Rat}
    (h : ∀ e, Below k l ε (U e) (V e)) : Below k l ε (fun a => U (g a) a) fun a => V (g a) a := fun w h0 hw => by
  have := lsum_mono (l := Enum.elems) fun e _ => h e (fun a => ind (e = g a) * w a)
    (fun a => Rat.mul_nonneg (ind_nonneg _) (h0 a)) fun a b hab => by simp only [hg a b hab, hw a b hab]
  unfold dealt at this ⊢
  rw [← expect_lsum, ← expect_lsum] at this
  simpa only [Rat.mul_assoc, lsum_pick] using this

theorem inv_nonneg (n : Nat) : (0 : Rat) ≤ 1 / 2 ^ n := by
  rw [Rat.div_def, Rat.one_mul]; exact Rat.le_of_lt (Rat.inv_pos.2 (Rat.pow_pos (by decide)))

theorem three_nonneg (n : Nat) : (0 : Rat) ≤ 3 / 2 ^ n := by
  rw [Rat.div_def]; exact Rat.mul_nonneg (by decide) (Rat.le_of_lt (Rat.inv_pos.2 (Rat.pow_pos (by decide))))

theorem two_add_one (N : Rat) : 2 / N + 1 / N ≤ 3 / N := by grind
theorem three_succ (n : Nat) (N : Rat) : 3 * (n : Rat) / N + 3 / N ≤ 3 * ((n + 1 : Nat) : Rat) / N := by
  rw [Rat.natCast_add]; grind
theorem le_add_nonneg {a b : Rat} (h : 0 ≤ b) : a ≤ a + b := by grind
theorem le_add_one {o a : Rat} (ho : o ≤ 1) (ha : 0 ≤ a) : o ≤ a + 1 := by grind

theorem check_poly {m} [GF.IsField m] (k a b c ξ : GF m) : ξ ^ 3 + ξ * k + c + (ξ + b) ^ 3 + (ξ + b) * (k + a) =
    UPoly.evalLow [c + b * (b * b + k + a), b * b + a, b] ξ := by
  simp only [UPoly.evalLow_cons, UPoly.evalLow_nil, GF.pow_succ, GF.pow_zero]
  grind

def addT (x e : G.Triple) : G.Triple := Vector.ofFn fun c => x[c] + e[c]
def check (x : G.Triple) : G.K := x[2] + x[1] ^ 3 + x[1] * x[0]

theorem addT_zeros (x : G.Triple) : addT x G.zeros = x :=
  Vector.ext fun c _ => by simp [addT, zeros, GF.add_zero]

theorem addT_cancel (x e : G.Triple) : addT x (addT x e) = e :=
  Vector.ext fun c _ => by simp [addT, ← GF.add_assoc, GF.add_self, GF.zero_add]

theorem addT_eq_iff (x e : G.Triple) : addT x e = x ↔ e = G.zeros :=
  ⟨fun h => by rw [← addT_cancel x e, h, ← addT_cancel x G.zeros, addT_zeros], fun h => h ▸ addT_zeros x⟩

/-- The error that the corrupt inputs cause depends only on the corrupt shares. -/
theorem local_error (l : List G.Party) (sid : Sid G) (shares : Vector G.Triple G.t) :
    Local l fun a => addT (G.interpolate sid.first fun p => a sid.first[p])
      (G.interpolate sid.first fun p => if sid.first[p] ∈ l then shares[p] else a sid.first[p]) := fun a b h => by
  refine Vector.ext fun c hc => ?_
  simp only [addT, interpolate, Fin.getElem_fin, Vector.getElem_ofFn, ← sumOver_add]
  refine sumOver_congr fun p => ?_
  by_cases hp : sid.first[p.val] ∈ l
  · simp only [h _ hp]
  · simp only [hp, ite_false, GF.add_self]

theorem all_then {S : Sig} {P : β → Prop} {p : Prog S α} {f : α → Prog S β} (h : ∀ a, All P (f a)) : All P (p.bind f) :=
  all_bind.2 (all_of_forall h _)

theorem keeps_corrupt (key pk) (a : Shares G) (keys) (q : Call G) (s : State G) (h1 : q.isPresign = false)
    (h2 : ∀ i, q ≠ .corrupt i) : All (fun r => r.2.corrupt = s.corrupt) (G.oracles key pk a keys q s) ∧
      ∀ b, G.oracles key pk b keys q s = G.oracles key pk a keys q s ∧ oracles1 G key pk b keys q s = G.oracles key pk a keys q s := by
  cases q with
  | presign => cases h1
  | corrupt i => exact absurd rfl (h2 i)
  | _ =>
    refine ⟨?_, fun _ => ⟨rfl, rfl⟩⟩
    simp only [oracles, bind_eq, pure_eq]
    repeat' first
      | with_reducible exact all_pure.2 rfl
      | (with_reducible refine all_then fun _ => ?_)
      | split

theorem ex_ite {m} (H : Query → BitVec m) (c : Prop) [Decidable c] (p q : Prog (RO m) α) (f) :
    ex H (if c then p else q) f = if c then ex H p f else ex H q f := by split <;> rfl

/-- Step P1, followed by `rest` with the results for success and for failure. -/
def withP1 (sid : Sid G) (coins : Vector (Coins G) G.n) (s : State G)
    (rest : (G.C.Presig → Prog G.C.O (Outcome G × State G)) → (G.K → Outcome G × State G) → Prog G.C.O (Outcome G × State G)) :
    Prog G.C.O (Outcome G × State G) :=
  if sid ∈ s.seen ∨ ¬sid.wellFormed then .pure (.refused, s) else
  (vec (bits _) G.n).bind fun κ => (G.expandAll sid κ (sid.signers.filter (· ∉ s.corrupt)) coins s.table).bind fun r =>
    let s' := { s with table := r.2, seen := sid :: s.seen
                       seeds := (sid.signers.filter (· ∉ s.corrupt)).map (fun p => ((sid, p), κ[p])) ++ s.seeds }
    rest (fun pre => (vec (vec GF.random _) _).bind fun rs => (vec (vec GF.random _) _).bind fun rk =>
      .pure (.ok (G.blob sid pre r.1 rs rk), { s' with sessions := (sid, pre, r.1) :: s.sessions })) fun v => (.badKey v, s')

def realCheck (x : G.Triple) (P : G.C.Key → Prog G.C.O α) (good : α → Prog G.C.O β) (bad : G.K → β) : Prog G.C.O β :=
  GF.random.bind fun ω => if ω * (x[2] + x[1] ^ 3 + x[1] * x[0]) ≠ 0 then .pure (bad (ω * (x[2] + x[1] ^ 3 + x[1] * x[0])))
    else (P x[0].val).bind good

def idealCheck (ok : Bool) (P : Prog G.C.O α) (good : α → Prog G.C.O β) (bad : G.K → β) : Prog G.C.O β :=
  if ok then P.bind good else GF.random.bind fun v => .pure (bad v)

theorem realCheck_eq (x : G.Triple) (P : G.C.Key → Prog G.C.O α) (good : α → Prog G.C.O β) (bad : G.K → β) :
    realCheck x P good bad = GF.random.bind fun ω =>
      if ω * check x ≠ 0 then .pure (bad (ω * check x)) else (P x[0].val).bind good := by
  unfold realCheck check; rfl

theorem sharesOk_iff (a : Shares G) (sid bad shares) : G.sharesOk a sid bad shares = true ↔
    (G.interpolate sid.first fun p => if sid.first[p] ∈ bad then shares[p] else a sid.first[p]) = G.interpolate sid.first fun p => a sid.first[p] := by
  unfold sharesOk; exact decide_eq_true_iff

theorem oracles1_presign (key pk) (a : Shares G) (keys sid shares coins) (s : State G) :
    oracles1 G key pk a keys (.presign sid shares coins) s =
      withP1 sid coins s (idealCheck (G.sharesOk a sid s.corrupt shares) (G.C.freshPresig key pk)) := rfl

theorem oracles_presign (key pk) (a : Shares G) (keys sid shares coins) (s : State G) :
    G.oracles key pk a keys (.presign sid shares coins) s = withP1 sid coins s (realCheck
      (G.interpolate sid.first fun p => if sid.first[p] ∈ s.corrupt then shares[p] else a sid.first[p])
      (G.C.freshPresig · pk)) := rfl

variable [hF : GF.IsField G.C.P.lam]

omit hF in
theorem check_triple (k ξ : G.K) : check (triple G k ξ) = 0 := by
  show ξ ^ 3 + ξ * k + ξ ^ 3 + ξ * k = 0
  rw [GF.add_assoc, GF.add_self]

/-- A non-zero error passes the check for at most two values of `ξ`. -/
theorem check_roots (k : G.K) {e : G.Triple} (he : e ≠ G.zeros) :
    (avg fun ξ => ind (check (addT (triple G k ξ) e) = 0)) ≤ 2 / 2 ^ G.C.P.lam := by
  have hc (ξ) : check (addT (triple G k ξ) e) = ξ ^ 3 + ξ * k + e[2] + (ξ + e[1]) ^ 3 + (ξ + e[1]) * (k + e[0]) := by
    simp [check, addT, triple]
  have hne : ¬(e[0] = 0 ∧ e[1] = 0 ∧ e[2] = 0) := fun h => he (Vector.ext fun c hc => by
    obtain rfl | rfl | rfl : c = 0 ∨ c = 1 ∨ c = 2 := by omega
    all_goals simp [zeros, h])
  simp only [hc]
  clear hc he
  generalize e[0] = a, e[1] = b, e[2] = c at *
  have hp : ∃ x ∈ [c + b * (b * b + k + a), b * b + a, b], x ≠ 0 := by
    by_cases hb : b = 0
    · subst hb
      simp only [GF.zero_mul, GF.add_zero, GF.zero_add]
      by_cases ha : a = 0
      · exact ⟨c, by simp, fun h => hne ⟨ha, rfl, h⟩⟩
      · exact ⟨a, by simp, ha⟩
    · exact ⟨b, by simp, hb⟩
  have hl := GF.roots_lt hp (Enum.nodup.filter fun ξ => UPoly.evalLow [c + b * (b * b + k + a), b * b + a, b] ξ = 0)
    fun x hx => of_decide_eq_true (List.mem_filter.1 hx).2
  simp only [check_poly]
  generalize hP : [c + b * (b * b + k + a), b * b + a, b] = P at hl ⊢
  have h3 : P.length = 3 := hP ▸ rfl
  refine Rat.le_trans (avg_ind_le_length (Enum.elems.filter fun ξ => UPoly.evalLow P ξ = 0) fun ξ h =>
    List.mem_filter.2 ⟨Enum.complete _, decide_eq_true h⟩) ?_
  rw [card_gf, Rat.natCast_pow]
  exact div_le_div_right' (Rat.le_of_lt (Rat.pow_pos (by decide))) (Rat.natCast_le_natCast (b := 2).2 (by omega))

/-- Unless the tested value is zero, the opened value is uniform. -/
theorem opened_le (φ : G.K) {B : G.K → Rat} {o : Rat} (hB : ∀ v, 0 ≤ B v) (ho : o ≤ 1) :
    (avg fun ω : G.K => if ω * φ ≠ 0 then B (ω * φ) else o) ≤ avg B + (ind (φ = 0) + 1 / 2 ^ G.C.P.lam) := by
  by_cases h : φ = 0
  · have h1 := avg_nonneg hB
    have h2 := inv_nonneg G.C.P.lam
    rw [ind_true h]
    refine avg_le fun ω => ?_
    rw [h, GF.mul_zero, ite_eq_right (by simp)]
    rw [← Rat.add_assoc]
    exact Rat.le_trans (le_add_one ho h1) (le_add_nonneg h2)
  · rw [ind_false h, Rat.zero_add,
      avg_inj (· * φ) (fun _ _ => GF.mul_right_cancel h) fun v => if v ≠ 0 then B v else o]
    refine Rat.le_trans (avg_mono (g := fun v => B v + ind (v = 0)) fun v => ?_) ?_
    · have := hB v
      by_cases hv : v = 0
      · rw [ite_eq_right (by simp [hv]), ind_true hv]; exact le_add_one ho this
      · rw [ite_eq_left hv, ind_false hv]; exact le_add_nonneg Rat.le_refl
    · rw [avg_add, avg_ind_eq, card_gf, Rat.natCast_pow]; exact Rat.le_refl

variable (hn : G.n < 2 ^ G.C.P.lam)
include hn

theorem avg_weight (hl : l.length < G.t) {w} (hw : Local l w) (x) : (avg fun co => w (G.shareOf x co)) = dealt 0 w := by
  rw [dealt_eq, avg_congr fun ξ => avg_shareOf hn hl hw (triple G 0 ξ) x, avg_const]

theorem below_const (hl : l.length < G.t) (c : Rat) : Below k l 0 (fun _ => c) fun _ => c := fun w _ hw => by
  rw [dealt_eq, dealt_eq]
  simp only [avg_mul_right, avg_weight hn hl hw, Rat.add_zero]
  exact Rat.le_refl

/-- Pay for an event that depends only on `ξ`. -/
theorem below_pay (hl : l.length < G.t) {U U' V} (h : Below k l ε U' V) (b : G.K → Rat) {δ : Rat} (hb : avg b ≤ δ)
    (hU : ∀ ξ co, U (G.shareOf (triple G k ξ) co) ≤ U' (G.shareOf (triple G k ξ) co) + b ξ) :
    Below k l (ε + δ) U V := fun w h0 hw => by
  have h1 : dealt k (fun a => w a * U a) ≤ dealt k (fun a => w a * U' a) + dealt 0 w * avg b := by
    have := avg_mono fun ξ => avg_mono fun co =>
      Rat.mul_le_mul_of_nonneg_left (hU ξ co) (h0 (G.shareOf (triple G k ξ) co))
    rw [dealt_eq k, dealt_eq k]
    simpa only [Rat.mul_add, avg_add, avg_mul_right, avg_weight hn hl hw, avg_mul_left] using this
  have h2 : dealt 0 (fun a => w a * (V a + (ε + δ))) = dealt 0 (fun a => w a * (V a + ε)) + dealt 0 w * δ := by
    simp only [dealt_eq, Rat.mul_add, avg_add, avg_mul_right, Rat.add_assoc]
  have h3 : dealt 0 w * avg b ≤ dealt 0 w * δ := Rat.mul_le_mul_of_nonneg_left hb (expect_nonneg _ h0)
  rw [h2]
  exact Rat.le_trans h1 (Rat.le_trans (Rat.add_le_add_right.2 (h w h0 hw)) (Rat.add_le_add_left.2 h3))

/-- Step P2. `I` interpolates the true shares, and `X` the ones that were input. -/
theorem below_check (hl : l.length < G.t) (I X : Shares G → G.Triple) (hI : ∀ x co, I (G.shareOf x co) = x)
    (hX : Local l fun a => addT (I a) (X a)) (B B' O : G.K → Shares G → Rat) (O' : Shares G → Rat)
    (hB0 : ∀ v a, 0 ≤ B v a) (hO1 : ∀ v a, O v a ≤ 1) (hB : ∀ v, Below k l ε (B v) (B' v)) (hO : Below k l ε (O k) O') :
    Below k l (ε + 3 / 2 ^ G.C.P.lam)
      (fun a => avg fun ω : G.K => if ω * check (X a) ≠ 0 then B (ω * check (X a)) a else O (X a)[0] a)
      fun a => if X a = I a then O' a else avg (B' · a) := by
  refine (below_split hX
    (U := fun e a => avg fun ω : G.K =>
      if ω * check (addT (I a) e) ≠ 0 then B (ω * check (addT (I a) e)) a else O (addT (I a) e)[0] a)
    (V := fun e a => if addT (I a) e = I a then O' a else avg (B' · a)) fun e => ?_).congr
    (fun a => by simp only [addT_cancel]) fun a => by simp only [addT_cancel]
  by_cases he : e = G.zeros
  · simp only [he, addT_zeros, ite_true]
    refine below_pay hn hl hO (fun _ => 0) ?_ fun ξ co => avg_le fun ω => ?_
    · rw [avg_const]; exact three_nonneg _
    · rw [hI, check_triple, GF.mul_zero, ite_eq_right (by simp), Rat.add_zero]; exact Rat.le_refl
  · simp only [addT_eq_iff, ite_eq_right he]
    refine below_pay hn hl (below_avg hB) (fun ξ => ind (check (addT (triple G k ξ) e) = 0) + 1 / 2 ^ G.C.P.lam)
      ?_ fun ξ co => ?_
    · rw [avg_add, avg_const]
      exact Rat.le_trans (Rat.add_le_add_right.2 (check_roots k he)) (two_add_one _)
    · simp only [hI]
      exact opened_le _ (B := (B · _)) (fun v => hB0 v _) (hO1 _ _)

/-- The same for programs. -/
theorem below_checked (H : Query → G.C.Ans) (hl : l.length < G.t) {I X : Shares G → G.Triple} (key : G.C.Key)
    (hI : ∀ x co, I (G.shareOf x co) = x) (hX : Local l fun a => addT (I a) (X a))
    {ok : Shares G → Bool} (hok : ∀ a, ok a = true ↔ X a = I a) {P : G.C.Key → Prog G.C.O α} {good : α → Prog G.C.O β}
    {bad : G.K → β} {U V : β → Shares G → Rat} (h0 : ∀ r a, 0 ≤ U r a) (h1 : ∀ r a, U r a ≤ 1)
    (hB : ∀ v, Below ⟨key⟩ l ε (U (bad v)) (V (bad v))) (hO : ∀ p, All (fun r => Below ⟨key⟩ l ε (U r) (V r)) (good p)) :
    Below ⟨key⟩ l (ε + 3 / 2 ^ G.C.P.lam) (fun a => ex H (realCheck (X a) P good bad) (U · a))
      fun a => ex H (idealCheck (ok a) (P key) good bad) (V · a) := by
  simp only [realCheck_eq, idealCheck, ex_ite, ex_bind, ex_pure, (samples_random _).ex, hok]
  exact below_check hn hl I X hI hX (fun v => U (bad v)) (fun v => V (bad v))
    (fun x a => ex H (P x.val) fun p => ex H (good p) (U · a)) (fun a => ex H (P key) fun p => ex H (good p) (V · a))
    (fun _ => h0 _) (fun _ _ => expect_le _ fun _ => expect_le _ fun _ => h1 _ _) hB
    (below_ex (U := fun p a => ex H (good p) (U · a)) (V := fun p a => ex H (good p) (V · a))
      (all_of_forall (fun p => below_ex (hO p)) _))

theorem below_presign (H : Query → G.C.Ans) (key : G.C.Key) (pk keys sid shares coins) (s : State G)
    (hs : s.corrupt.length < G.t) (U V : Outcome G × State G → Shares G → Rat)
    (h0 : ∀ r a, 0 ≤ U r a) (h1 : ∀ r a, U r a ≤ 1)
    (h : ∀ r s', s'.corrupt = s.corrupt → Below ⟨key⟩ s.corrupt ε (U (r, s')) (V (r, s'))) :
    Below ⟨key⟩ s.corrupt (ε + 3 / 2 ^ G.C.P.lam) (fun a => ex H (G.oracles key pk a keys (.presign sid shares coins) s) (U · a))
      fun a => ex H (oracles1 G key pk a keys (.presign sid shares coins) s) (V · a) := by
  refine Below.congr ?_ (fun a => congrArg (ex H · (U · a)) (oracles_presign key pk a keys sid shares coins s))
    fun a => congrArg (ex H · (V · a)) (oracles1_presign key pk a keys sid shares coins s)
  unfold withP1
  by_cases hi : sid ∈ s.seen ∨ ¬sid.wellFormed
  · simp only [ite_eq_left hi]
    exact (h _ s rfl).mono (fun _ h => h) (le_add_nonneg (three_nonneg _))
  simp only [ite_eq_right hi, ex_bind]
  refine below_ex (all_of_forall (fun κ => below_ex (all_of_forall (fun r => ?_) _)) _)
  exact below_checked hn H hs (I := fun a => G.interpolate sid.first fun p => a sid.first[p]) (P := (G.C.freshPresig · pk)) key
    (fun x co => interpolate_shareOf hn (Nat.zero_lt_of_lt hs) x co (Classical.byContradiction fun h => hi (.inr fun e => h (of_decide_eq_true e).1)))
    (local_error s.corrupt sid shares) (fun a => sharesOk_iff a sid _ shares) h0 h1 (fun _ => h _ _ rfl)
    fun _ => all_then fun _ => all_then fun _ => all_pure.2 (h _ _ rfl)

/-- One oracle call. -/
theorem below_step (hf : G.f < G.t) (H : Query → G.C.Ans) (key : G.C.Key) (pk keys) (q : Call G) (s : State G)
    (hs : s.corrupt.length ≤ G.f) (U V : G.Api.R q × State G → Shares G → Rat)
    (h0 : ∀ r a, 0 ≤ U r a) (h1 : ∀ r a, U r a ≤ 1)
    (h : ∀ r s', s'.corrupt.length ≤ G.f → Below ⟨key⟩ s'.corrupt ε (U (r, s')) (V (r, s'))) :
    Below ⟨key⟩ s.corrupt (if q.isPresign then ε + 3 / 2 ^ G.C.P.lam else ε)
      (fun a => ex H (G.oracles key pk a keys q s) (U · a)) fun a => ex H (oracles1 G key pk a keys q s) (V · a) := by
  have hsame (r s') (e : s'.corrupt = s.corrupt) : Below ⟨key⟩ s.corrupt ε (U (r, s')) (V (r, s')) :=
    e ▸ h r s' (e ▸ hs)
  cases hq : q.isPresign
  · rw [ite_eq_right (by simp)]
    by_cases hc : ∃ i, q = .corrupt i
    · obtain ⟨i, rfl⟩ := hc
      simp only [oracles1, oracles]
      by_cases hi : i ∈ s.corrupt ∨ G.f ≤ s.corrupt.length
      · simp only [ite_eq_left hi]; exact h _ s hs
      · simp only [ite_eq_right hi]
        exact (below_split (l := i :: s.corrupt) (g := fun a => a i) (fun a b e => e i (by simp)) fun e =>
          h (some ⟨e, Vector.ofFn (G.pairKey keys i), s.seeds.filter fun e => e.1.2 = i⟩) { s with corrupt := i :: s.corrupt }
            (Nat.lt_of_not_le fun h => hi (.inr h))).mono (fun _ => List.mem_cons_of_mem _) Rat.le_refl
    · obtain ⟨hk, he⟩ := keeps_corrupt key pk (fun _ => G.zeros) keys q s hq fun i e => hc ⟨i, e⟩
      exact (below_ex (H := H) (U := U) (V := V) (hk.mono fun r => hsame r.1 r.2)).congr
        (fun a => by rw [(he a).1]) fun a => by rw [(he a).2]
  · rw [ite_eq_left rfl]
    cases q with
    | presign sid shares coins =>
      exact below_presign hn H key pk keys sid shares coins s (Nat.lt_of_le_of_lt hs hf) U V h0 h1 hsame
    | _ => cases hq

theorem below_run (hf : G.f < G.t) (H : Query → G.C.Ans) (key : G.C.Key) (pk keys) {F : α × State G → Rat}
    (h0 : ∀ r, 0 ≤ F r) (h1 : ∀ r, F r ≤ 1) (A : Prog G.Api α) (qp : Nat) (hA : A.AtMost Call.isPresign qp)
    (s : State G) (hs : s.corrupt.length ≤ G.f) :
    Below ⟨key⟩ s.corrupt (3 * (qp : Rat) / 2 ^ G.C.P.lam)
      (fun a => ex H (A.simulate (G.oracles key pk a keys) s) F) fun a => ex H (A.simulate (oracles1 G key pk a keys) s) F := by
  induction A generalizing qp s with
  | pure x =>
    refine (below_const hn (by omega) (F (x, s))).mono (fun _ h => h) ?_
    have hu := inv_nonneg G.C.P.lam
    rw [Rat.div_def] at hu ⊢
    exact Rat.mul_nonneg (Rat.mul_nonneg (by decide) Rat.natCast_nonneg) (by rwa [Rat.one_mul] at hu)
  | unif n c ih => simp only [simulate_unif, ex_unif]; exact below_avg fun i => ih i qp (hA i) s hs
  | query q c ih =>
    obtain ⟨hq, hA⟩ := atMost_query.1 hA
    simp only [simulate_query, ex_bind]
    have := below_step (ε := 3 * ((if q.isPresign then qp - 1 else qp : Nat) : Rat) / 2 ^ G.C.P.lam) hn hf H key pk keys q s hs
      (fun r a => ex H (simulate (S := G.Api) (S' := G.C.O) (σ := State G) (G.oracles key pk a keys) (c r.1) r.2) F)
      (fun r a => ex H (simulate (S := G.Api) (S' := G.C.O) (σ := State G) (oracles1 G key pk a keys) (c r.1) r.2) F)
    replace := this (fun _ _ => expect_nonneg _ h0) (fun _ _ => expect_le _ h1) fun r => ih r _ (hA r)
    refine this.mono (fun _ h => h) ?_
    split
    · next hp =>
      obtain ⟨n, rfl⟩ : ∃ n, qp = n + 1 := ⟨qp - 1, by have := hq hp; omega⟩
      exact three_succ n _
    · exact Rat.le_refl

end KeyCheck

theorem keyHop (G : Group) [GF.IsField G.C.P.lam] (hf : G.f < G.t) (hn : G.n < 2 ^ G.C.P.lam) : KeyHop G := by
  intro α H k pk keys A qp hA F h0 h1
  have := KeyCheck.below_run hn hf H k pk keys h0 h1 A qp hA {} (Nat.zero_le _) (fun _ => 1) (fun _ => by decide)
    fun _ _ _ => rfl
  simpa only [KeyCheck.dealt, Rat.one_mul, expect_add, expect_const] using this

end Thr
end Faest
