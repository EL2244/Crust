import Moulin.Engine.Rules
/-! # The engine under an honest coordinator, part 1: one party's messages -/
open Common.Coin Moulin Moulin.Engine
noncomputable section
namespace MoulinUnaided.Engine.Witness
open Classical Finset
open scoped ENNReal
variable {G : Setup} {α σ : Type}

/-- The tests that a copy of the party's steps may leave out. -/
inductive Test | e1 | e3 | ownE2 | e2 | e4 | ownE5 | binds | claims | ko | e6 | e7
/-- All draws of a party but its pieces of tosses. `pad` is not drawn: `sent` reads it as the pad on Ko, and `taped`
leaves it zero. -/
structure Tape (G : Setup) where
  (x : FirstDraws G) (ga : Fin 2 → Fin 1 → O) (u : Fin 192 → Cell → Fp) (pm : Fin 192 → O)
  (mw : Engine.Part G → O) (me : Relation G → O) (cu gb : Fin 2 → Fin 1 → O) (pad : O)
/-- All draws of party `j`, made at the start. -/
def taped (j : Party G) : PartyProg G (Tape G) := do
  let two (p : PartyProg G ℤ) : PartyProg G (Fin 2 → Fin 1 → O) := family fun _ => family fun _ => elt 1 p
  let x ← drawn j; let ga ← two (draw (.wide 13 28143753123)); let u ← unif _
  let pm ← family fun _ => elt 1 (draw (.wide 45 0)); let (mw, me) ← secrets j (.wide 3 0)
  pure ⟨x, ga, u, pm, mw, me, ← two (interval (3 * 2 ^ 47)), ← two (draw (.wide 15 881438214802)), 0⟩
namespace Tape
variable (τ : Tape G) (D : Scene G) (j : Party G) (γ : O)
/-- The square of the secret key. -/
def os (_ : Fin 1) : O := τ.x.w .sk * τ.x.w .sk
/-- The noise of that square under the joint key. -/
def on (r : Fin 1) : O := τ.x.e1 r * τ.x.w .sk + τ.x.e0 r * τ.x.w .uk
/-- The secrets that the relations read. -/
def w : Engine.Part G → O | .lk r => τ.ga 0 r - τ.os r | y => τ.x.w y
/-- The masks of the proof for these secrets. -/
def mask : Engine.Part G → O | .lk r => τ.cu 0 r + τ.gb 0 r | y => τ.mw y
/-- The masks for the noise terms. -/
def noise : Relation G → O | .ko r => τ.cu 1 r + τ.gb 1 r | l => τ.me l
/-- The responses to the challenge `γ`. -/
def z : Engine.Part G → O := τ.mask + γ • τ.w
/-- The three vectors that the projections test. -/
def v : Slot G → O | .ph k => D.phase τ.x k | .sk => τ.x.w .sk | .uk => τ.x.w .uk | .e0 r => τ.x.e0 r | .e1 r => τ.x.e1 r
                   | .rk i e => τ.x.w (.rk i e) | .e2 i e => τ.x.e (.ua i e) | .e3 g => τ.x.e (.ub g)
/-- The masked projections. -/
def pr : Fin 3 → Fin 256 → ℤ := τ.x.ym + D.proj (τ.v D)
/-- The mask on the hidden cells of pair `p`. -/
def hm (p : Fin 192) : O := uncell fun c => if D.L.Shown D.t p c then 0 else τ.u p c
/-- The party's own product of the two phases of pair `p`. -/
def ow (p : Fin 192) : O := D.dot p (D.phase τ.x) (D.phase τ.x)
/-- The message of JointKey, with the pad that the coordinator named. -/
def key (pad : O) : Engine.Field G → O | .line (.ko r) => cut 41 (D.plain τ.w (.ko r) + τ.ga 1 r - τ.on r + pad) | _ => 0
/-- Each field that the party sends. Ko stands less its pad, which changes no sum if the pads sum to zero. -/
def sent : Engine.Field G → O
  | .line (.ko r) => cut 41 (D.plain τ.w (.ko r) + τ.ga 1 r - τ.on r + τ.pad) - τ.pad
  | .x p => D.third j (fun p => D.J (τ.w .sk) (fun r => τ.w (.lk r)) p - τ.ow D p + near (τ.pm p) (τ.ow D p + τ.hm D p)) p
  | .line (.cl c) => pos (Relation.cl (G := G) c).mod (D.Ξ c (six τ.x.ym) (τ.v D) (τ.w .sk) (fun r => τ.w (.lk r)) + τ.x.gm c)
  | .tau l => tau (D.map τ.mask + τ.noise) l
  | .z (.rk i e) => τ.z γ (.rk i e) | .z .ck => τ.z γ .ck
  | f => D.first τ.x 0 f
/-- The party's test E3 on the masked claims. -/
def E3 : Prop := ∀ l d, Engine.Inner (9 * 2 ^ 152) (15 * 2 ^ 134) (τ.x.cu l d + co (D.weigh l d (τ.ow D) 0) 0)
/-- The party's test E4 on the masked square of the key. -/
def E4 : Prop := ∀ r, ∀ n < 16384, Engine.Inner (3 * 2 ^ 47) (17 * 2 ^ 15) (co (τ.cu 0 r - γ * τ.os r) n) ∧
  Engine.Inner (3 * 2 ^ 47) (17 * 2 ^ 15) (co (τ.cu 1 r - γ * τ.on r) n)
/-- The party passes its own tests. -/
def Goes : Prop := E2 1 (τ.pr D) ∧ τ.E3 D ∧ τ.E4 γ ∧ D.Binds {j} 1 γ (τ.sent D j γ) (τ.z γ)
/-- The party's steps on the tape, with `c` as its values for the first three tosses. The tests in `skip` are left out. -/
def replay (skip : Set Test) (c : Fin 3 → Coins G) : Steps G (Kept G) := do
  let test (n : Test) (p : Prop) : Steps G Unit := guard (n ∈ skip ∨ p)
  let step (D : Scene G) (γ : O) (n : ℕ) (f : Engine.Field G) : O := if f.step = n then τ.sent D j γ f else 0
  let (r1, D) ← D.exchange j 1 { body.ring := step D 0 1 }
  let σ : Var → Fp := Sum.elim (fun y => cell (D.phase τ.x y.1) y.2) 0
  let (r2, D) ← D.exchange j 2 { body.ring := τ.key D (padOf r1.held), echo := some .one, dealing := D.dealing j σ τ.x.loose, coin := c 0 }
  test .e1 D.E1
  let D := { D with c1 := r2.coin.1 }
  test .ownE2 (E2 1 (τ.pr D))
  let (r3, D) ← D.exchange j 3 { body := { ring := step D 0 3, pr := τ.pr D }
                                 echo := if D.t.to.isSome then some .four else none }
  test .e2 (E2 D.T r3.body.pr)
  let σ : Var → Fp := Sum.elim (σ ∘ .inl) fun y => D.back j r3 y - cell (τ.hm D y.1) y.2
  let (some out, h, seen) ← D.shows j σ r2.given (program D.L r3.body.cells r3.g) ⟨r3.g, 0, []⟩ [] | failure
  let c2 : Coin2 := (← opening .two (c 1)).2.1
  let lane (l : Fin 3) : Form × Fp :=
    ∑ x : Fin 192 × Cell with D.L.Shown D.t x.1 x.2, c2.2 l (.inl x) • (one (.inr x), r3.body.cells x.1 x.2) +
      ∑ i : Fin 2097152, c2.2 l (.inr i) • seen.getD i 0
  let D := { D with c2 := c2, lane := lane }
  test .e3 (τ.E3 D)
  let (_, D) ← D.exchange j 6 { body.ring := step D 0 6 }
  let γ := challenge (← opening .three (c 2)).2.2
  test .e4 (τ.E4 γ)
  test .ownE5 (D.Binds {j} 1 γ (τ.sent D j γ) (τ.z γ))
  let (_, D) ← D.exchange j 8 { body.ring := step D γ 8 }
  let z := D.answer γ
  test .binds (D.Binds D.t.old D.T γ D.V z)
  test .claims (∀ c, D.err γ D.V z (.cl c) = 0)
  test .ko (∀ r, size (z (.lk r)) ≤ 27 * 2 ^ 45 * D.T ∧ size (D.err γ D.V z (.ko r)) ≤ 27 * 2 ^ 45 * D.T)
  test .e6 (D.E6 r3.body.pr)
  test .e7 D.E7
  pure ⟨σ, r2.given, out, h, r3.body.cells, seen, τ.x.loose⟩
end Tape
/-- The same steps on fresh draws. -/
def copy (skip : Set Test) (D : Scene G) (j : Party G) : Steps G (Kept G) := do
  let τ ← taped j
  let c ← (unif (Fin 3 → Coins G) : PartyProg G _)
  τ.replay D j skip c
/-- With no test left out, the copy acts as the party does, against any coordinator. -/
def Copied : Prop := ∀ (G : Setup) (D : Scene G) j exact (σ : Type) (h : Network G σ) u,
  flows exact h (copy ∅ D j).run u = flows exact h (do D.party j (← drawn j) : Steps G _).run u

/-- The keys that a party holds. -/
structure Keys where (sk uk : O) (rk : Fin 6 → O)
/-- These keys as secrets of the relations. -/
def Keys.part (k : Keys) (j : Party G) : Engine.Part G → O
  | .sk => k.sk | .uk => k.uk | .rk i e => if i = j then k.rk e else 0 | _ => 0
variable (D : Scene G) (j : Party G) (m : Engine.Field G → O) (k : Keys)
/-- Each field lies in its subring, and a list has the party's entry at its own place alone. -/
def Shaped : Prop := ∀ f, In f.stride (m f) ∧ ∀ i ≠ j, f.Of i → m f = 0
/-- The party's part of the three vectors, centred. -/
def read (s : Slot G) : O := cen (match s with | .e0 _ | .e1 _ => QK | .e2 .. | .e3 _ => Q0 | _ => Q) (shownSide m s + D.secret (k.part j) s)
/-- The keys and the three vectors are short. -/
def Item1 : Prop := (∀ x, size (k.part j x) ≤ 48) ∧
  ∀ i s, D.Has i s → size (read D j m k s) ≤ match s with | .ph _ => 9 * 2 ^ 48 | _ => 48
/-- What the field Ko holds beyond the keys. -/
def gap (r : Fin 1) : O := cen QK (m (.line (.ko r)) - D.V (.kb r) * k.sk - D.V (.ka r) * k.uk)
/-- The masked square that it carries. -/
def lk (r : Fin 1) : O := rounded Γ (gap D m k r)
/-- That square and its noise are in range. -/
def Item2 : Prop := ∀ r, size (lk D m k r) ≤ 53 * 2 ^ 37 ∧ size (gap D m k r - Γ • lk D m k r) ≤ 53 * 2 ^ 37
/-- The distance of coefficient `n` of the message for pair `p` from the party's part of the product. -/
def δ (p : Fin 192) (n : ℕ) : ℚ := let J := D.J k.sk (lk D m k) p + if ∀ i ∈ D.t.old, j ≤ i then D.J0 p else 0
  Q * Int.fract (co (m (.x p)) n / 2 ^ (40 + Nat.size (15 * D.T)) - (co J n * invQ Moulin.P : ℤ) / Q : ℚ)
/-- The value modulo `P` that this distance carries. -/
def ζ (p : Fin 192) (n : ℕ) : ℤ := round (Moulin.P * δ D j m k p n / Q)
/-- The mask on the hidden cells of pair `p`, as read from the message. -/
def hm (p : Fin 192) : O := poly 1 fun n => -Q * ζ D j m k p n
/-- The mask is zero on opened cells, and the noise of the product is in range. -/
def Item3 : Prop := ∀ p ∈ D.pairs, (∀ c, D.L.Shown D.t p c → cell (hm D j m k p) c = 0) ∧
  ∀ n < 16384, |δ D j m k p n - ζ D j m k p n * Q / Moulin.P| ≤ 2 ^ 86 + Q / 2 ^ (40 + Nat.size (15 * D.T) + 1)
/-- The digits of the opening claims are in range and sum to zero. -/
def Item4 : Prop := ∀ l : Fin 3,
  let ln (d : ℕ) := co (cen Q (nth (fun c => m (.line (.cl c)) - D.Ξ c 0 0 k.sk (lk D m k)) (12 + 8 * l + d))) 0
  (∀ d < 8, |ln d| ≤ 73 * 2 ^ 149) ∧ ((∑ d ∈ range 8, 45 ^ d * ln d : ℤ) : Fp) = 0
/-- The tests E5 and E6 for one party alone. -/
def Lines (γ : O) (pr : Fin 3 → Fin 256 → ℤ) : Prop :=
  let z := ({ D with V := fun | .ka r => D.V (.ka r) | .kb r => D.V (.kb r) | f => m f } : Scene G).answer γ
  D.Binds {j} 1 γ m z ∧ (∀ c, D.err γ m z (.cl c) = 0) ∧
    (∀ r, size (z (.lk r)) ≤ 27 * 2 ^ 45 ∧ size (D.err γ m z (.ko r)) ≤ 27 * 2 ^ 45) ∧ ({ D with V := m } : Scene G).E6 pr
/-- An honest party's messages, with Ko less its pad, are well formed, whatever the coordinator returns or names as the
pad. -/
def Own : Prop := ∀ (G : Setup) (D : Scene G) j (τ : Tape G) (c : Coin3) (pad : O), G.Ok → D.t.Ok → D.s.Rings → j ∈ D.t.old →
  τ ∈ (lawD false (taped j)).support → let τ : Tape G := { τ with pad := pad }
  let γ := challenge c; let m := τ.sent D j γ; let k : Keys := ⟨τ.w .sk, τ.w .uk, fun e => τ.w (.rk j e)⟩
  Shaped j m ∧ Item1 D j m k ∧ Item2 D m k ∧ Item3 D j m k ∧ Item4 D m k ∧
    (∀ i ∈ D.cts, read D j m k (.ph i) = D.phase τ.x i) ∧ (∀ p ∈ D.pairs, cell (hm D j m k p) = cell (τ.hm D p)) ∧
    (τ.E4 γ → D.Binds {j} 1 γ m (τ.z γ) → Lines D j m γ (τ.pr D))
/-- The decoding of the sum of `T` messages of Multiply. -/
def products (T : ℕ) : O → O := onCo fun c => rnd (Moulin.P * c) (2 ^ (40 + Nat.size (15 * T))) * -Q
/-- The cell belongs to a ciphertext or a pair of the run. -/
def InRun (L : Layout G) (v : Var) : Prop := v.elim (·.1.val < L.cts) (·.1.val < L.pairs.length)
/-- If each party's messages are well formed, each test on the sums passes and products are exact. -/
def Sums : Prop := ∀ (G : Setup) (D : Scene G) (m : Party G → Engine.Field G → O) (k : Party G → Keys), G.Ok → D.t.Ok →
  D.L.Fits D.t → let S := D.t.old; let Summed (n : ℕ) := ∀ f : Engine.Field G, f.step ≤ n → D.V f = ∑ j ∈ S, m j f
  let val := D.L.exact fun x => ∑ j ∈ S, cell (read D j (m j) (k j) (.ph x.1)) x.2
  ((∀ j ∈ S, Shaped j (m j)) → ∀ f, In f.stride (∑ j ∈ S, m j f) ∧ ∀ i ∈ S, f.Of i → ∑ j ∈ S, m j f = m i f) ∧
  (Summed 2 → (∀ j ∈ S, Item1 D j (m j) (k j) ∧ Item2 D (m j) (k j)) → D.E1 ∧
    ((∀ j ∈ S, Item3 D j (m j) (k j)) → ∀ p ∈ D.pairs, ∀ c, cell (products D.T (∑ j ∈ S, m j (.x p))) c =
      val (.inr (p, c)) + ∑ j ∈ S, cell (hm D j (m j) (k j) p) c) ∧
    (Summed 6 → (∀ j ∈ S, Item4 D (m j) (k j)) → (∀ l, (D.lane l).2 = (D.lane l).1.on val + (D.lane l).1.2 ∧
      ∀ v, (D.lane l).1.1 v ≠ 0 → InRun D.L v) → D.E7)) ∧
  ∀ pr : Party G → Fin 3 → Fin 256 → ℤ, ((∀ j ∈ S, E2 1 (pr j)) → E2 D.T (∑ j ∈ S, pr j)) ∧
    ∀ γ, Summed 8 → (∀ j ∈ S, Shaped j (m j) ∧ Lines D j (m j) γ (pr j)) → D.E5 γ ∧ D.E6 (∑ j ∈ S, pr j)
end MoulinUnaided.Engine.Witness
