import Ml87.Glaze.Moulin.Engine.Rules
import Ml87.Glaze.Moulin.Proof.Engine.Old
-- A copy of `Moulin.Proof.Engine.RedrawRear`, cut to what is used here, with no constant changed.
noncomputable section
namespace Moulin.Engine.Redraw
open Classical Finset
variable {G : Setup}

structure Lists (G : Setup) where
  (n : Hidden fun _ : Fin 176 => 1) (b : Hidden fun _ : Fin 4 => 1) (c : Hidden fun _ : Fin 44 => 16)
  (k : Hidden fun i : Fin 86 => if i.val < 2 then 1 else 128) (cuL : Fin 3 → Fin 8 → ℤ) (cu : Fin 2 → O) (u : Field G → O)
section
variable (j : Party G)
def part (b : Fin 4 → O) (c : Fin 44 → O) : Part G → O
  | .sk => b 0 | .uk => b 1 | .rk i e => if i = j then nth c e else 0 | _ => 0
def noise (c : Fin 44 → O) : Relation G → O | .ua i e => if i = j then nth c (6 + e) else 0 | .ub g => nth c (12 + g) | _ => 0
def slot (n : Fin 176 → O) (b : Fin 4 → O) (c : Fin 44 → O) : Slot G → O
  | .ph i => n i | .sk => b 0 | .uk => b 1 | .e0 r => nth b (2 + r) | .e1 r => nth b (3 + r)
  | .rk i e => part j b c (.rk i e) | .e2 i e => noise j c (.ua i e) | .e3 g => noise j c (.ub g)
end
variable (D : Scene G) (j : Party G) (a : Lists G) (m : Field G → O) (res : Fin 176 → O) (R : Slot G → O)
def cross (b : Fin 4 → O) (r : Fin 2) : O := let i : Fin 1 := 0
  if r.val < 1 then b 0 * (R .sk) + R .sk * (b 0)
  else nth b (3 + i) * R .sk + R (.e1 i) * b 0 + nth b (2 + i) * R .uk + R (.e0 i) * b 1
def ph (i : Fin 176) : O := R (.ph i)
def cr (n : Fin 176 → O) (p : Fin 192) : O := if p ∈ D.pairs then D.dot p n (ph R) + D.dot p (ph R) n else 0
def wp (p : Fin 192) : O := D.dot p (ph R) (ph R)
def mixed (val : Var → Fq) (held : Fin 192 → Cell → Fq) (p : Fin 192) : O :=
  uncell fun c => if D.L.Shown D.t p c then val (.inr (p, c)) else held p c
def closing (D3 : Scene G) (c3 : Coins G) (lf : Fin 2 → O) (ko : Fin 1 → O) (pr sums : Fin 3 → Fin 256 → ℤ) (N : Fin 192 → O)
    (lane : Fin 3 → Fq) (kept : Kept G) : Steps G (Kept G) := do
  let γ := challenge c3.2.2
  let crL (n : Fin 176 → O) (z : Fin 24) := co (D.weigh (z / 8) (z % 8) (cr D3 R n) n) 0
  let hl := (← a.n.hintℤ 2 (.wide 51 0) crL) - crL res
  let t (l : Fin 3) := moved (fun d => nth hl (8 * l + d) + a.cuL l d)
    (lane l - ∑ d ∈ range 8, 45 ^ d * (co (D.weigh l d (wp D3 R) 0) 0 : Fq))
  let const (c : Fin 36) : ℤ := if c.val < 12 then ∑ r : Fin 256, D.η c r * nth pr (c / 4) r else
    let l := (c.val - 12) / 8; let d := (c.val - 12) % 8
    co (D.weigh l d (wp D3 R + N) fun i => -((π0 : ℤ) • m (.ct i))) 0 + nth (nth t l) d
  let B : Field G → O | .line (.ko r) => ko r
                      | .line (.cl c) => let y := a.u (.line (.cl c)); pos (Relation.cl (G := G) c).mod (y + (const c - co y 0 : ℤ))
                      | f => m f
  let zb ← a.b.hint 3 (.wide 3 0) (fun _ : Fin 2 => 1) fun b i => γ * nth b i
  let zc ← a.c.times 1 γ; let zk ← a.k.times 0 γ
  let zl := γ • lf + (← a.b.hint 1 (.wide 15 881438214802) (fun _ => 1) fun b => -γ • cross R b) + a.cu
  let z : Part G → O | .lk r => nth zl r | p => coverW zk (part j (nth zb ·) zc) p
  let ze : Relation G → O | .ko r => nth zl (1 + r) | l => coverE zk (noise j zc) l
  let m6 : Field G → O | .line (.cl c) => B (.line (.cl c)) | .tau l => tau (D.map z + ze - γ • D.b B) l | _ => 0
  let (_, D) ← D.exchange j 6 { body.ring := m6 }
  let _ ← opening .three c3
  D.finish j γ (m + m6) z sums
  pure kept
def second (pad : O) (σ : Var → Fq) (loose : Inputs) : Steps G (Kept G) := do
  let c3 ← toss
  let lf ← a.b.hint 0 (.wide 13 28143753123) (fun _ => 1) (cross R)
  let yr (r : Fin 1) := R .sk * (R .sk) + nth lf r
  let ko (r : Fin 1) := Γ • yr r + nth lf (1 + r) + R (.e1 r) * R .sk + R (.e0 r) * R .uk - D.V (.kb r) * R .sk - D.V (.ka r) * R .uk
  let (r2, D) ← D.exchange j 2 { body.ring := fun | .line (.ko r) => cut 41 (ko r + pad) | _ => 0
                                 echo := some .one, dealing := D.dealing j σ loose, coin := some (← toss) }
  guard D.E1
  let D := { D with c1 := r2.coin.1 }
  let pr : Fin 3 → Fin 256 → ℤ := ![(← a.n.hintℤ 0 (.wide 21 182778553957199204) fun n => D.proj (slot j n 0 0) 0) -
      D.proj (slot j res 0 0) 0, ← a.b.hintℤ 2 (.wide 5 5778) fun b => D.proj (slot j 0 b 0) 1,
    ← a.c.hintℤ 0 (.wide 6 0) fun c => D.proj (slot j 0 0 c) 2]
  let hp := (← a.n.hint 1 (.wide 45 0) (fun _ => 1) (cr D R)) - cr D R res
  let val := D.values σ R
  let held ← (Common.Coin.unif (Fin 192 → Cell → Fq) : PartyProg G _)
  let v := mixed D val held
  let N (p : Fin 192) := D.J (-R .sk) yr p - D.dot p D.ct D.ct
  let (r3, D4) ← D.products j (fun p => N p + wp D R p + near (hp p) (v p - wp D R p)) pr
  let (kept, D5) ← D4.middle j (Sum.elim (σ ∘ .inl) fun z => val (.inr z) - cell (v z.1) z.2 + D4.back j r3 z) r2.given loose r3
  closing D5 j a m res R D c3 lf ko pr r3.body.pr N (fun l => (D5.lane l).1.on (Sum.elim (σ ∘ .inl) (val ∘ .inr))) kept
def rear (sh : (Slot G → O) → Spot → Fq) (loose : Inputs) : Steps G (Kept G) := do
  let (r1, D) ← D.exchange j 1 { body.ring := m }
  let some keys := r1.rest | failure
  let R := D.rest D.V m keys
  guard (D.Good R)
  second D j a m res R (padOf r1.held) (Sum.elim (sh R) 0) loose
def lists : Steps G (Lists G) := do
  let n ← hidden (fun _ : Fin 176 => 1) P (.wide 16 9062201101803) [0.0324, 0.0035, 0.0004]
  let b ← hidden (fun _ : Fin 4 => 1) 1 .small [0.0006, 0.0006, 0.0026, 0.0035]
  let c ← hidden (fun _ : Fin 44 => 16) 1 .small [0.0004, 0.0035]
  let k ← covers
  let cuL : Fin 3 → Fin 8 → ℤ ← family fun _ => family fun _ => interval (G := G) (9 * 2 ^ 152)
  let cu : Fin 2 → O ← family fun _ => elt 1 (interval (G := G) (3 * 2 ^ 47))
  guard ((∀ l d, Inner (9 * 2 ^ 152) (15 * 2 ^ 134) (cuL l d)) ∧ ∀ r, ∀ i < 16384, Inner (3 * 2 ^ 47) (17 * 2 ^ 15) (co (cu r) i))
  let u : Field G → O ← (flat : PartyProg G _)
  pure ⟨n, b, c, k, cuL, cu, u⟩
def Lists.msg (y : Field G → O) : Field G → O :=
  D.first ⟨part j a.b.known a.c.known, noise j a.c.known, a.n.known, (nth a.b.known <| 2 + ·), (nth a.b.known <| 3 + ·), 0, 0, 0, 0⟩
    fun | .cm g => a.u (.cm g) | .line .ca => a.u (.line .ca) | .line (.cb g) => a.u (.line (.cb g)) | f => y f
def Lists.rem (y : Field G → O) (i : Fin 176) : O := cen π0 (pos Q (D.s.a i * a.b.known 0 + a.n.known i + y (.ct i)))
def samples3 (u : Field G → O) : Field G → O
  | .line (.ua i c) => if i = j then u (.line (.ua i c)) else 0 | .line (.ub g) => u (.line (.ub g))
  | .kb r => u (.kb r) | .ka r => u (.ka r) | .ct k => u (.ct k) | _ => 0
def veil (u : Secrets) : Code G := fun D j _ => do
  let y := samples3 j (← (flat : PartyProg G (Field G → O)))
  let a ← lists
  rear D j a (a.msg D j y) (a.rem D y) (fun R v => u.1 v - cell (R (.ph v.1)) v.2) u.2
theorem formed_eq (y : Field G → O) (x : FirstDraws G) : D.formed y j x = lists >>= fun a =>
    rear D j a (a.msg D j y) (a.rem D y) (fun _ v => cell (a.n.known v.1 - a.rem D y v.1) v.2) x.loose := by
  unfold Scene.formed lists
  simp only [bind_assoc, pure_bind]
  rfl
end Moulin.Engine.Redraw
