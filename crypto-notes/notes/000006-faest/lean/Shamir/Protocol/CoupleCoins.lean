import Shamir.Protocol.CoupleDefs
import Shamir.Protocol.Basic
import Shamir.Protocol.Paths
import Rep3.Protocol.Coins
/-! The change of variables, with the program's coins. -/
namespace Faest.Shamir.Cpl
open Rep3 hiding Proc Trace Net View Seed Protocol Action World Acts Env Setting Simulator joined allJoined
open List (finRange range)
open Paths
variable {n : Nat} {G : Committee n}

theorem pool_update (me : Me G) (op inbox) : (me.update op inbox).pool = me.receive op.batches me.pool inbox := by cases op <;> rfl

theorem receive_congr (s : Source G) (count pool) {a b : Inbox n G.ν} (h : 0 < count → ∀ j t k p, a j (.deal t k p) = b j (.deal t k p)) :
    s.receive count pool a = s.receive count pool b := by
  have : (s.receive count pool a).share = (s.receive count pool b).share := by
    funext r t j k
    simp only [Source.receive]
    split
    · next x => simp only [h (by omega)]
    · rfl
  exact congrArg (Pool.mk · (s.pads count pool)) this

section
variable {F F' : Full G} (hc : F'.corrupt = F.corrupt) (hs : F'.streams = F.streams) (hi : F'.input = F.input) (ht : F'.sent = F.sent)
  {k : Nat} (hp : F'.path.take k = F.path.take k)
include hc hs hi ht hp

omit hc in
theorem source_take {r} (l : r < k) : F'.op r = F.op r ∧ F'.source r = F.source r ∧ F'.got r = F.got r := by
  have o : F'.op r = F.op r := opAt_of_take hp l
  have t : F'.path.take r = F.path.take r := by
    have := congrArg (List.take r) hp
    rwa [List.take_take, List.take_take, Nat.min_eq_left (by omega)] at this
  exact ⟨o, funext fun i => by simp only [Full.source, o, hs, hi], funext fun i => funext fun j => by
    simp only [Full.got, o, ht, Committee.place, t]⟩

theorem deal_take {r} (l : r < k) (d : 0 < (F.op r).batches) (i j t a p) : F'.inbox r i j (.deal t a p) = F.inbox r i j (.deal t a p) := by
  obtain ⟨o, s, g⟩ := source_take hs hi ht hp l
  have f (X : Full G) (x : X.op r = F.op r) : X.forces r i = false := by
    unfold Full.forces; rw [x]; revert d; cases F.op r <;> simp [Op.batches]
  simp only [Full.inbox, Full.message, Full.messageOf, f F' o, f F rfl, o, hc, g]
  split
  · rfl
  · simp only [Bool.false_eq_true, ite_false, Me.message]
    have e (X : Full G) : (X.me r j).i = j := rfl
    rw [e, e, Tw.readKey_map, Tw.readKey_map]
    split
    · have c (X : Full G) : (X.me r j).content (F.op r) i (.deal t a p) = (X.source r j).dealing i (.deal t a p) := by
        cases F.op r <;> rfl
      rw [c, c, s]
    · rfl

theorem pool_take {r} (l : r ≤ k) (i) : (F'.state r i).pool = (F.state r i).pool := by
  induction r with
  | zero => rfl
  | succ r ih =>
    obtain ⟨o, s, -⟩ := source_take hs hi ht hp (r := r) l
    have e (X : Full G) : (X.state (r + 1) i).pool = (X.source r i).receive (X.op r).batches (X.state r i).pool (X.inbox r i) :=
      pool_update (X.me r i) _ _
    rw [e, e, o, s, ih (by omega)]
    exact receive_congr _ _ _ fun d => deal_take hc hs hi ht hp l d i

theorem coin_take {r j u} (l : r < k) (x : F.op r = .draw [(.wire (.coin j), .F2)] u) :
    F'.sharing (r + 1) (.wire (.coin j)) = F.sharing (r + 1) (.wire (.coin j)) := by
  funext i
  obtain ⟨o, s, -⟩ := source_take hs hi ht hp l
  have e (X : Full G) (y : X.op r = .draw [(.wire (.coin j), .F2)] u) :
      X.sharing (r + 1) (.wire (.coin j)) i = (X.source r i).double (X.state (r + 1) i).pool .F2 0 := by
    rw [show (X.state (r + 1) i).pool = _ from pool_update (X.me r i) (X.op r) (X.inbox r i)]
    show ((X.me r i).update (X.op r) (X.inbox r i)).share _ = _
    rw [y]
    simp [Me.update, Me.drawn, Op.draws, Me.shamirShare]
  rw [e F' (o.trans x), e F x, s, pool_take hc hs hi ht hp l]
end

def CoinAt (R : Full G) (j r : Nat) : Prop := ∃ u, R.op r = .draw [(.wire (.coin j), .F2)] u

open Classical in
noncomputable def coinBit (R : Full G) (j : Nat) : Bool :=
  if h : ∃ r, CoinAt R j r then K.bit (R.worth (R.sharing (h.choose + 1) (.wire (.coin j)))) else false

section
variable {R : Full G} {C : Choice n} {P : Program} {D : Nat}

theorem coin_place (g : R.Good C P D) {j r} (e : CoinAt R j r) : j < P.coins ∧ ∃ a b, R.branch C = a ++ .coin j :: b := by
  obtain ⟨u, e⟩ := e
  obtain ⟨a, i, b, m, x, -, -, ⟨j', rfl, -, h⟩ | ⟨_, _, _, -, h⟩ | ⟨extra, _, h⟩⟩ := g.place e
  · cases h; exact ⟨(g.wellFormed.allowed _ _ _ x).1, a, b, x⟩
  · cases h
  · have : (Item.pad (a.length, m), Subfield.big) ∈ certDraw (a.length, m) (C.settings.vars a m) extra := by simp [certDraw]
    rw [← h] at this; simp at this

theorem coinBit_eq (g : R.Good C P D) {j r} (e : CoinAt R j r) :
    R.worth (R.sharing (r + 1) (.wire (.coin j))) = .ofBool (coinBit R j) := by
  have ex : ∃ r, CoinAt R j r := ⟨r, e⟩
  have d {s} (e : CoinAt R j s) : (Item.wire (.coin j), Subfield.F2) ∈ (R.op s).draws := by obtain ⟨u, e⟩ := e; rw [e]; simp [Op.draws]
  have : ex.choose = r := g.drawn_unique ⟨_, d ex.choose_spec⟩ ⟨_, d e⟩
  rw [coinBit, dite_eq_left ex, this, ← Subfield.proj_F2]
  exact (g.worth_mem .F2 fun i _ p => (g.drawn_field (d e) (r + 1) i).1 p).symm

theorem coin_base {hw x c} (s : Solves R hw x c) (j) : hw (.coin j) = .ofBool (c j) :=
  s.rest _ fun _ p _ => by unfold outWire; split <;> nofun
end

theorem ofBool_xor (a b : Bool) : (GF.ofBool a : K) + GF.ofBool (b ^^ a) = GF.ofBool b := by
  cases a <;> cases b <;> simp [GF.ofBool] <;> grind

theorem ofBool_inj {a b : Bool} (h : (GF.ofBool a : K) = GF.ofBool b) : a = b := by
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

structure Parts : Prop where
  offset : OffsetStep
  solve : SolveStep
  fit : FitStep
  hid : HidStep
  quiet : QuietStep
  balance : BalanceStep
  mirror : MirrorStep

theorem couple (S : Parts) : CoupleStep := by
  intro n I input sent empty out
  obtain ⟨shift, hs⟩ := S.offset n I
  let E (c : BitVec I.P.coins) (σ : I.Ω) := I.full σ (fun _ _ => []) sent (out c)
  let x (a : Party) (b : Nat) : Bool := decide (b < I.P.inputs a) && (input (I.G.roles.owner a b) a).getD b false
  let k (c : BitVec I.P.coins) (σ : I.Ω) (j : Nat) : Bool := c.getLsbD j ^^ coinBit (E c σ) j
  have ex (c σ) := (S.solve n I.G (E c σ) I.C I.P I.D x (k c σ) (I.good ..)).1
  let hw (c σ) := (ex c σ).choose
  have sol (c σ) : Solves (E c σ) (hw c σ) x (k c σ) := (ex c σ).choose_spec
  let θ (c σ) := theta (E c σ) (hw c σ) x
  let Ψ (y : BitVec I.P.coins × I.Ω) : I.Ω := y.2 ^^^ shift (I.path (out y.1)) (θ y.1 y.2)
  let F (c : BitVec I.P.coins) (τ : I.Ω) := I.full τ input sent (out c)
  have fit (c σ) : (θ c σ).Fits (E c σ) I.P := S.fit n I.G _ I.C I.P I.D _ x _ (I.good ..) (sol c σ) fun a b h => by
    simp only [x, Bool.and_eq_true, decide_eq_true_eq] at h
    refine ⟨h.1, ?_⟩
    cases e : I.corrupt (I.G.roles.owner a b)
    · exact e
    · rw [empty _ e] at h; simp at h
  have sh (c σ) : Shifted (F c (Ψ (c, σ))) (E c σ) (θ c σ) := hs σ _ input sent (out c) _ (fit c σ) fun a b l => by
    simp [θ, theta, x, l]
  have hid (c σ) := S.hid n I.G _ I.C I.P I.D _ x _ (I.good σ (fun _ _ => []) sent (out c)) (sol c σ)
  have quiet (c σ) := S.quiet n I.G _ _ I.C I.P I.D _ x _ (I.good ..) (sol c σ) (hid c σ) (sh c σ)
  have coins (c σ) : (F c (Ψ (c, σ))).HasCoins c.getLsbD := fun r j u e => by
    have gE : (E c σ).Good I.C I.P I.D := I.good ..
    have tw := twinStep n I.G _ _ _ I.C I.P I.D gE (sh c σ) (r + 1) fun s _ => quiet c σ s
    have h := (hid c σ).drawn r _ u (.wire (.coin j), .F2) (r + 1) e (by simp) (by omega)
    have w := gE.worth_shift (x := (F c (Ψ (c, σ))).sharing (r + 1) (.wire (.coin j))) fun i hi p => (tw i hi).share (.wire (.coin j)) p
    refine Eq.trans w ?_
    rw [h]
    show (E c σ).worth ((E c σ).sharing (r + 1) (.wire (.coin j))) + hw c σ (.coin j) = _
    rw [coinBit_eq gE ⟨u, e⟩, coin_base (sol c σ)]
    exact ofBool_xor ..
  refine ⟨Ψ, ?_, fun c σ => ⟨coins c σ, θ c σ, fit c σ, sh c σ,
    S.balance n I.G _ _ I.C I.P I.D _ x _ (I.good ..) (sol c σ) (hid c σ) (sh c σ) (quiet c σ)⟩⟩
  classical
  let junk (y : BitVec I.P.coins × I.Ω) : BitVec I.P.coins := bvOfFn _ fun j =>
    if ∃ r, CoinAt (E y.1 y.2) j r then coinBit (E y.1 y.2) j else y.1.getLsbD j
  refine Reg.snd.comp (Reg.of_inj (e := fun y => (junk y, Ψ y)) ?_)
  intro ⟨c, σ⟩ ⟨c', σ'⟩ e
  obtain ⟨e1, e2⟩ := Prod.mk.inj e
  have same {a j b b'} (u : Three.follow I.C.listing (out c).opened = a ++ .coin j :: b)
      (v : Three.follow I.C.listing (out c').opened = a ++ .coin j :: b') : c.getLsbD j = c'.getLsbD j := by
    have p : I.path (out c) = I.C.settings.path I.P.inputs (a ++ .coin j :: b) := by rw [← u]; rfl
    have p' : I.path (out c') = I.C.settings.path I.P.inputs (a ++ .coin j :: b') := by rw [← v]; rfl
    have o : (F c (Ψ (c, σ))).op (pos I.C.settings I.P.inputs a) = .draw [(.wire (.coin j), .F2)] (I.C.settings.supply a 0) := by
      show opAt (I.path _) _ = _; rw [p]; exact coinAt ..
    have h := coins c σ (pos I.C.settings I.P.inputs a) j _ o
    have h' := coins c' σ' (pos I.C.settings I.P.inputs a) j _ (by show opAt (I.path _) _ = _; rw [p']; exact coinAt ..)
    rw [← e2] at h'
    have st := coin_take (F := F c (Ψ (c, σ))) (F' := F c' (Ψ (c, σ))) rfl rfl rfl rfl (k := pos I.C.settings I.P.inputs a + 1) (by
        show (I.path _).take _ = (I.path _).take _
        rw [p, p']; exact take_instr _ _ _ _ _ _ (Nat.le_refl _)) (Nat.lt_succ_self _) o
    rw [st] at h'
    exact ofBool_inj (h.symm.trans h')
  have eo : out c' = out c := by
    have v (c) := I.valid.listing.computes (I.inputs input sent) c fun _ => 0
    have : I.P.run (I.inputs input sent) c' = I.P.run (I.inputs input sent) c := by
      rw [← v, ← v]
      exact (Three.Coins.run_eq _ _ _ fun _ _ _ _ x y => same (by rw [v c] at x; exact x) (by rw [v c'] at y; exact y)).symm
    simp only [out, this]
  have e3 := bvOfFn_inj e1
  have at' (j r) : CoinAt (E c' σ') j r ↔ CoinAt (E c σ) j r := by simp only [CoinAt, E, Full.op, Inst.full, eo]
  have ec : c = c' := bv_ext fun j l => by
    by_cases h : ∃ r, CoinAt (E c σ) j r
    · obtain ⟨r, h⟩ := h
      obtain ⟨-, a, b, u⟩ := coin_place (I.good ..) h
      exact same u (eo ▸ u)
    · simpa only [at', ite_eq_right h] using e3 j l
  subst ec
  have ek : k c σ' = k c σ := funext fun j => congrArg (c.getLsbD j ^^ ·) <| by
    by_cases h : ∃ r, CoinAt (E c σ) j r
    · have l := (coin_place (I.good ..) h.choose_spec).1
      have := e3 j l
      rw [ite_eq_left h, ite_eq_left (h.imp fun r => (at' j r).2)] at this
      exact this.symm
    · rw [coinBit, coinBit, dite_eq_right h, dite_eq_right fun u => h (u.imp fun r => (at' j r).1)]
  have m := S.mirror n I.G _ _ I.C I.P I.D _ x _ (I.good ..) (sol c σ) (hid c σ) (sh c σ) (quiet c σ)
  have m' := S.mirror n I.G _ _ I.C I.P I.D _ x _ (I.good ..) (sol c σ') (hid c σ') (sh c σ') (quiet c σ')
  rw [← e2, ek] at m'
  have eh : hw c σ = hw c σ' := (S.solve n I.G _ I.C I.P I.D x _ (I.good ..)).2 _ _ m.1 m'.1
  have et : θ c σ = θ c σ' := by simp only [θ]; rw [← m.2, ← m'.2, eh]
  simp only [Ψ, et] at e2
  rw [(BitVec.xor_left_inj _).1 e2]

end Faest.Shamir.Cpl
