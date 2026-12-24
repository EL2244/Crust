import Frm.GameSecEx
import Frm.SelShare
namespace Frm.Pre.Lms
open Skel Skel.Prog Skel.Dist Comp Classical Frm.Std
variable {h p w : Nat} {V In HX HY α : Type} (L : Lms h p w V In HX HY)

/-- Openings among all sets, of all maps that read only the named records. -/
def par : BoxPar Bool (Pl h p w → V) (Pl h p w → V) :=
  ⟨id, fun _ => True, fun G φ => ∀ a b, (∀ g ∈ G, a g = b g) → φ a = φ b, fun _ => L.v0⟩
abbrev Tb (h p w : Nat) (V : Type) := Pl h p w → V
abbrev AQ (h p w : Nat) (V In HX : Type) :=
  SH Bool In HX ⊕ ((Bool × Act Nat In) ⊕ ((BN Bool (Lab Nat In) (Tb h p w V) (Tb h p w V) ⊕ SA Bool) ⊕ HX))
abbrev AA (h p w : Nat) (V In HY : Type) :=
  SB (SPb Bool V V) HY ⊕ (Unit ⊕ ((BD Bool (Lab Nat In) (Tb h p w V) (Tb h p w V) ⊕ SC (SPb Bool V V) V) ⊕ HY))
abbrev Adv (h p w : Nat) (V In HX HY α : Type) := Prog (AQ h p w V In HX) (AA h p w V In HY) α
/-- Give the key, and draw slot j for both parties. -/
def setup (j : Nat) (k : V → Adv h p w V In HX HY α) : Adv h p w V In HX HY α :=
  .ask (.inr (.inr (.inl (.inr (.give false))))) fun _ => .ask (.inr (.inr (.inl (.inr (.new j [false, true]))))) fun _ =>
  .ask (.inr (.inr (.inl (.inr (.hand j false))))) fun _ => .ask (.inr (.inr (.inl (.inr .pub)))) fun a => match a with
    | .inr (.inr (.inl (.inr (.pub (.inl pk))))) => k pk
    | _ => Prog.fail
/-- Approve m at the honest party and let it begin. -/
def start (j : Nat) (m : In) (k : Adv h p w V In HX HY α) : Adv h p w V In HX HY α :=
  .ask (.inl (.approve (false, m, none))) fun _ => .ask (.inr (.inl (false, .begin j m))) fun _ => k
/-- Read the value of the last request, deliver it, and let the honest party go on. -/
def turn (j : Nat) (m : In) (k : Tb h p w V → Adv h p w V In HX HY α) : Adv h p w V In HX HY α :=
  .ask (.inr (.inr (.inl (.inl .log)))) fun a => match a with
    | .inr (.inr (.inl (.inl (.log (e :: _))))) =>
      .ask (.inr (.inr (.inl (.inl (.allow e.1 e.2.1))))) fun _ => .ask (.inr (.inl (false, .next j m))) fun _ => k e.2.2
    | _ => Prog.fail
def hash (x : HX) (k : HY → Adv h p w V In HX HY α) : Adv h p w V In HX HY α :=
  .ask (.inr (.inr (.inr x))) fun a => match a with | .inr (.inr (.inr y)) => k y | _ => Prog.fail
/-- The program of LMS on one-time slots (o = true) or on slots that are declared reusable (o = false). -/
def prg (o : Bool) : Prg Bool (SPb Bool V V) In Nat (Tb h p w V) (Tb h p w V) HX HY := { L.sel.prg Bool with once := o }
/-- The protocol over the resource for openings, on n slots. -/
noncomputable abbrev real (o : Bool) (n : Nat) (uY : List HY) := scheme (L.prg o) Sec.pair uY ((box L.par).on (L.sel.src Bool n))

theorem f_gen : L.sel.gen = L.seeds.map L.key := rfl
theorem f_pub (k) : L.sel.pub k = L.root (sk k) := rfl
theorem f_leaf {j} (hj : j < 2 ^ h) (k) : L.sel.leaf j k = L.table (sk k) j := if_pos hj
theorem f_pre (t) : L.sel.pre t = L.rand.map fun α => (t .idx, withRand t α) := rfl
theorem f_idx (x j) : L.table x j .idx = L.num j := rfl
theorem f_sk (x) : sk (L.key x) = x := rfl
theorem f_rand (t α) : L.sel.proj L.sel.first (withRand t α) .rand = α := rfl
theorem f_gather (x j α y) (a : Tb h p w V) : L.gather j y a (L.sel.proj (L.sel.rev (L.dig y)) (withRand (L.table x j) α)) =
    L.sig x j (a .rand) y := by
  simp [gather, sig, Sel.proj, sel, withRand, table]

section steps
variable (o : Bool) (n : Nat) (uY : List HY) (x : Fin (2 ^ h) → Fin p → V) (j : Nat) (r₀ : V)
noncomputable def sr : PSt Bool V (Tb h p w V) :=
  ⟨L.key x, [false], put (fun _ => none) j (some ([false, true], L.num j, withRand (L.table x j) r₀)), [(j, false)]⟩
noncomputable def cf : Cache (SPb Bool V V) (Tb h p w V) :=
  put (put (fun _ => none) 0 (some (.inl (L.root x), L.key x))) (j + 1)
    (some (.inr ([false, true], L.num j), withRand (L.table x j) r₀))
def pd : List (SPb Bool V V) := [.inl (L.root x), .inr ([false, true], L.num j)]
def rq (m : In) (t : Nat) (s : Pl h p w → Bool) : Req Bool (Lab Nat In) (Tb h p w V) (Tb h p w V) :=
  ⟨(j, m, t), [false, true], [0, j + 1], fun v => L.sel.proj s (v (j + 1))⟩
def ov (s : Pl h p w → Bool) : Tb h p w V := L.sel.proj s (withRand (L.table x j) r₀)
abbrev LoS (h p w : Nat) (V In HX HY : Type) :=
  (BSt Bool (SPb Bool V V) (Lab Nat In) (Tb h p w V) (Tb h p w V) × PSt Bool V (Tb h p w V)) × Table HX HY
noncomputable def lo : Step (LoS h p w V In HX HY) (RH Bool In Nat (Tb h p w V) (Tb h p w V) HX) (BB (SPb Bool V V) (Tb h p w V) ⊕ HY) :=
  (((box L.par).on (L.sel.src Bool n)).par (oracle uY)).hon
noncomputable def stp : Step ((Bool → Frm.PSt Bool (SPb Bool V V) In Nat (Tb h p w V) (Tb h p w V)) × LoS h p w V In HX HY)
    (AQ h p w V In HX) (AA h p w V In HY) := (L.real o n uY).sys.step

theorem rq_val (m t s) : (L.rq j m t s).fn ((L.cf x j r₀).val fun _ => L.v0) = L.ov x j r₀ s := by simp [rq, ov, cf, Cache.val, put]
theorem E_opn (m t s lg al τ G) : ((opn false (L.rq j m t s)).run (L.lo n uY) ((⟨L.cf x j r₀, lg, al⟩, L.sr x j r₀), τ)).E G =
    G ((), ((⟨L.cf x j r₀, (false, L.rq j m t s, L.ov x j r₀ s) :: lg, al⟩, L.sr x j r₀), τ)) := by
  simp +contextual [lo, rq, ov, cf, sr, f_pub, f_sk, Res.sys, Proto.on, Res.par, oracle, run, party, box, wrap, Prog.run, Prog.map, Prog.bind, Sec.pair, par, infos, opn, inR, HP.prog,
    read1, readAll, put, Cache.keep, Cache.val, BSt.Asked, Dist.map, preSrc, Sel.two, mkS, hbind, Sel.src, call]
theorem E_adv0 (m lg al τ G) :
    ((advance (L.prg o) false j (L.pd x j) [false, true] m []).run (L.lo n uY) ((⟨L.cf x j r₀, lg, al⟩, L.sr x j r₀), τ)).E G =
    G (.wait (L.pd x j) m [] (L.rq j m 1 L.sel.first),
      ((⟨L.cf x j r₀, (false, L.rq j m 1 L.sel.first, L.ov x j r₀ L.sel.first) :: lg, al⟩, L.sr x j r₀), τ)) :=
  (E_run_map _ _ _ _ _).trans (L.E_opn n uY x j r₀ m 1 _ lg al τ _)
theorem E_adv1 (m a lg al τ G) :
    ((advance (L.prg o) false j (L.pd x j) [false, true] m [a]).run (L.lo n uY) ((⟨L.cf x j r₀, lg, al⟩, L.sr x j r₀), τ)).E G =
    (lazy uY τ (L.pt (L.root x) (L.num j) (a .rand) m)).E fun y => G (.wait (L.pd x j) m [a] (L.rq j m 2 (L.sel.rev (L.dig y.1))),
      ((⟨L.cf x j r₀, (false, L.rq j m 2 (L.sel.rev (L.dig y.1)), L.ov x j r₀ (L.sel.rev (L.dig y.1))) :: lg, al⟩, L.sr x j r₀), y.2)) := by
  have a0 : ∀ s y G, (L.lo n uY (s, τ) (.inr y)).E G = (lazy uY τ y).E fun r => G (.inr r.1, (s, r.2)) := fun s y G => E_map _ _ _
  have nx : (L.prg o).next j (L.pd x j) m [a] = .ask (L.pt (L.root x) (L.num j) (a .rand) m) fun y =>
      .ret (some (L.rq j m 2 (L.sel.rev (L.dig y))).fn) := rfl
  simp only [advance, nx, HP.prog, inR, Prog.bind, E_ask, a0]
  exact E_congr _ fun y => (E_run_map _ _ _ _ _).trans (L.E_opn n uY x j r₀ m 2 _ lg al y.2 _)
theorem E_adv2 (m a b s G) : ((advance (L.prg o) false j (L.pd x j) [false, true] m [a, b]).run (L.lo n uY) s).E G = G (.done, s) :=
  E_ret _ _ _ _
theorem E_turn (pb vs) {m ps r} (e : (ps false).ph ((L.prg o).name j m) = .wait pb m vs r) (hW : r.W = [false, true]) (c v lg al s τ)
    (k : _ → Adv h p w V In HX HY α) (G) :
    ((turn j m k).run (L.stp o n uY) (ps, ((⟨c, (false, r, v) :: lg, al⟩, s), τ))).E G =
    ((advance (L.prg o) false j pb [false, true] m (if r.lab.2.2 = 0 then [] else vs ++ [r.fn (c.val fun _ => L.v0)])).run (L.lo n uY)
      ((⟨c, (false, r, v) :: lg, (false, r) :: al⟩, s), τ)).E fun z =>
        ((k v).run (L.stp o n uY) (put ps false { ps false with ph := put (ps false).ph ((L.prg o).name j m) z.1 }, z.2)).E G := by
  simp [turn, stp, lo, real, scheme, e, hW, E_run_bind, Res.sys, Proto.on, Res.par, oracle, run, party, box, wrap, Prog.run, Prog.map, Prog.bind, Sec.pair, par, infos, opn, inR, HP.prog,
    read1, readAll, put, Cache.keep, Cache.val, BSt.Asked, Dist.map, preSrc, Sel.two, mkS, hbind, Sel.src, call]
theorem E_start {m ps} (e : (ps false).ph ((L.prg o).name j m) = .idle) {c} (hc : c = (fun _ => none) ∨ c = L.cf x j r₀) (lg al τ)
    (k : Adv h p w V In HX HY α) (G) :
    ((start j m k).run (L.stp o n uY) (ps, ((⟨c, lg, al⟩, L.sr x j r₀), τ))).E G =
    ((if o then (opn false ⟨(j, m, 0), [false, true], [], fun _ _ => L.v0⟩).map fun _ =>
        .wait (L.pd x j) m [] ⟨(j, m, 0), [false, true], [], fun _ _ => L.v0⟩
      else advance (L.prg o) false j (L.pd x j) [false, true] m []).run (L.lo n uY) ((⟨L.cf x j r₀, lg, al⟩, L.sr x j r₀), τ)).E fun z =>
        (k.run (L.stp o n uY) (put ps false ⟨(false, m, none) :: (ps false).appr, put (ps false).ph ((L.prg o).name j m) z.1⟩, z.2)).E G := by
  have g : (L.prg o).G j = [0, j + 1] := rfl
  have u : ∀ a b, (L.prg o).W j [a, .inr b] = some b.1 := fun _ _ => rfl
  have pp : ∀ (f : Bool → Frm.PSt Bool (SPb Bool V V) In Nat (Tb h p w V) (Tb h p w V)) a b, put (put f false a) false b = put f false b :=
    fun f a b => funext fun i => by cases i <;> simp [put]
  rcases hc with rfl | rfl <;>
    simp [start, stp, lo, real, scheme, e, g, u, pp, E_run_bind, sr, cf, pd, f_pub, f_sk, Approved, Res.sys, Proto.on, Res.par, oracle, run, party, box, wrap, Prog.run, Prog.map, Prog.bind, Sec.pair, par, infos, opn, inR, HP.prog,
    read1, readAll, put, Cache.keep, Cache.val, BSt.Asked, Dist.map, preSrc, Sel.two, mkS, hbind, Sel.src, call] <;> rfl
theorem E_pair {m ps} (e : (ps false).ph ((L.prg o).name j m) = .wait (L.pd x j) m [] (L.rq j m 1 L.sel.first)) (lg al) :
    ∃ (ps' : HY → _) (lg' : HY → _) (al' : HY → _), (∀ y nm, nm ≠ (L.prg o).name j m → (ps' y false).ph nm = (ps false).ph nm) ∧
    ∀ τ (k : _ → _ → Adv h p w V In HX HY α) G, ((turn j m fun a => turn j m (k a)).run (L.stp o n uY)
      (ps, ((⟨L.cf x j r₀, (false, L.rq j m 1 L.sel.first, L.ov x j r₀ L.sel.first) :: lg, al⟩, L.sr x j r₀), τ))).E G =
      (lazy uY τ (L.pt (L.root x) (L.num j) r₀ m)).E fun y =>
        ((k (L.ov x j r₀ L.sel.first) (L.ov x j r₀ (L.sel.rev (L.dig y.1)))).run (L.stp o n uY)
          (ps' y.1, ((⟨L.cf x j r₀, lg' y.1, al' y.1⟩, L.sr x j r₀), y.2))).E G := by
  let r := fun y => L.rq j m 2 (L.sel.rev (L.dig y))
  let t := fun y => put ps false { ps false with
    ph := put (ps false).ph ((L.prg o).name j m) (.wait (L.pd x j) m [L.ov x j r₀ L.sel.first] (r y)) }
  refine ⟨fun y => put (t y) false { t y false with ph := put (t y false).ph ((L.prg o).name j m) .done },
    fun y => (false, r y, L.ov x j r₀ (L.sel.rev (L.dig y))) :: (false, L.rq j m 1 L.sel.first, L.ov x j r₀ L.sel.first) :: lg,
    fun y => (false, r y) :: (false, L.rq j m 1 L.sel.first) :: al, fun y nm ne => by simp [t, put, ne], fun τ k G => ?_⟩
  rw [L.E_turn o n uY j _ _ e rfl, if_neg nofun, rq_val, List.nil_append, E_adv1]
  refine E_congr _ fun ⟨y, τ'⟩ => ?_
  rw [L.E_turn o n uY j (L.pd x j) [L.ov x j r₀ L.sel.first] ?f rfl, if_neg nofun, rq_val, List.singleton_append, E_adv2]
  case f => simp [put]
theorem E_setup (hj : j < 2 ^ h) (hn : j < n) (k : V → Adv h p w V In HX HY α) (g : α → Rat) :
    ((setup j k).out (L.real o n uY).sys).E g = L.seeds.E fun x => L.rand.E fun r₀ =>
      ((k (L.root x)).run (L.stp o n uY) (fun _ => {}, ((⟨fun _ => none, [], []⟩, L.sr x j r₀), []))).E fun r => g r.1 := by
  simp [Prog.out, setup, stp, real, scheme, sr, hn, f_gen, f_pub, L.f_leaf hj, f_pre, f_idx, f_sk, Res.sys, Proto.on, Res.par, oracle, run, party, box, wrap, Prog.run, Prog.map, Prog.bind, Sec.pair, par, infos, opn, inR, HP.prog,
    read1, readAll, put, Cache.keep, Cache.val, BSt.Asked, Dist.map, preSrc, Sel.two, mkS, hbind, Sel.src, call]
theorem E_hashA (y ps s τ) (k : _ → Adv h p w V In HX HY α) (G) : ((hash y k).run (L.stp o n uY) (ps, (s, τ))).E G =
    (lazy uY τ y).E fun r => ((k r.1).run (L.stp o n uY) (ps, (s, r.2))).E G := by
  simp [hash, stp, real, scheme, Res.sys, Proto.on, Res.par, oracle, run, party, box, wrap, Prog.run, Prog.map, Prog.bind, Sec.pair, par, infos, opn, inR, HP.prog,
    read1, readAll, put, Cache.keep, Cache.val, BSt.Asked, Dist.map, preSrc, Sel.two, mkS, hbind, Sel.src, call]
theorem E_verify (pk m σ ps s τ) (g : Bool → Rat) :
    ((viaHash (L.verify pk m σ)).run (L.stp o n uY) (ps, (s, τ))).E (fun r => g r.1) =
    (lazy uY τ (L.pt pk (L.num σ.j) σ.α m)).E fun r => g (decide (σ.j < 2 ^ h ∧ L.top σ r.1 = pk)) := by
  simp [verify, viaHash, stp, real, scheme, Res.sys, Proto.on, Res.par, oracle, run, party, box, wrap, Prog.run, Prog.map, Prog.bind, Sec.pair, par, infos, opn, inR, HP.prog,
    read1, readAll, put, Cache.keep, Cache.val, BSt.Asked, Dist.map, preSrc, Sel.two, mkS, hbind, Sel.src, call]
end steps

/-- One session with its echo. The two opened tables give the signature, which goes to the verifier. -/
noncomputable def session (j : Nat) (m : In) : Adv h p w V In HX HY Bool :=
  setup j fun pk => start j m (turn j m fun _ => turn j m fun a => turn j m fun b =>
    hash (L.pt pk (L.num j) (a .rand) m) fun y => viaHash (L.verify pk m (L.gather j y a b)))
/-- **A session completes**: with one corrupt party of two, the values that the protocol opens form a valid signature. -/
theorem runs {j n : Nat} (hj : j < 2 ^ h) (hn : j < n) (m : In) {uY : List HY} (hY : uY ≠ []) (hs : L.seeds.mass = 1)
    (hr : L.rand.mass = 1) : ((L.session j m).out (L.real true n uY).sys).Pr id = 1 := by
  refine (L.E_setup true n uY j hj hn _ _).trans ?_
  refine (E_congr _ fun x => (E_congr _ fun r₀ => ?_).trans hr).trans hs
  rw [L.E_start true n uY x j r₀ ?a (.inl rfl), if_pos rfl, E_run_map]
  case a => rfl
  have e0 : ∀ lg al G, ((opn false ⟨(j, m, 0), [false, true], [], fun _ _ => L.v0⟩).run (L.lo n uY)
      ((⟨L.cf x j r₀, lg, al⟩, L.sr x j r₀), [])).E G = G ((), ((⟨L.cf x j r₀,
        (false, ⟨(j, m, 0), [false, true], [], fun _ _ => L.v0⟩, fun _ => L.v0) :: lg, al⟩, L.sr x j r₀), [])) := fun lg al G => by
    simp [lo, Res.sys, Proto.on, Res.par, oracle, run, party, box, wrap, Prog.run, Prog.map, Prog.bind, Sec.pair, par, infos, opn, inR, HP.prog,
    read1, readAll, put, Cache.keep, Cache.val, BSt.Asked, Dist.map, preSrc, Sel.two, mkS, hbind, Sel.src, call]
  rw [e0, L.E_turn true n uY j (L.pd x j) [] ?a rfl, if_pos rfl, E_adv0]
  case a => simp [put]
  dsimp only
  generalize hps : put _ false _ = ps₁
  obtain ⟨ps, lg, al, -, e⟩ := L.E_pair (α := Bool) true n uY x j r₀ (m := m) (ps := ps₁) (by simp [← hps, put]) _ _
  rw [e, E_lazy_none rfl]
  refine (E_congr _ fun y => ?_).trans (mass_unif hY)
  have r1 : L.ov x j r₀ L.sel.first .rand = r₀ := rfl
  dsimp only
  rw [E_hashA, r1, E_lazy_some (y := y) (τ := [(_, y)]) (if_pos rfl)]
  refine (L.E_verify true n uY _ _ _ _ _ _ fun b => ind (id b)).trans ?_
  rw [ov, ov, f_gather, E_lazy_some (y := y) (by simp [look, sig, f_rand])]
  simp [L.top_sig x hj, show ∀ a, (L.sig x j a y).j = j from fun _ => rfl, hj]

/-- From two signatures on one leaf: on each chain, go up from a value at or below the digit of y. -/
def mix (y₁ y₂ y : HY) (σ₁ σ₂ : LSig h p V) : LSig h p V :=
  { σ₁ with ys := fun i => if L.dig y₁ i ≤ L.dig y i then L.chain σ₁.j i (L.dig y₁ i) (L.dig y i - L.dig y₁ i) (σ₁.ys i)
      else L.chain σ₁.j i (L.dig y₂ i) (L.dig y i - L.dig y₂ i) (σ₂.ys i) }
/-- Each digit of y is at least the digit of y₁ or the digit of y₂. -/
def Covers (y₁ y₂ y : HY) : Prop := ∀ i, L.dig y₁ i ≤ L.dig y i ∨ L.dig y₂ i ≤ L.dig y i
theorem mix_sig {y₁ y₂ y : HY} (c : L.Covers y₁ y₂ y) (x j r) : L.mix y₁ y₂ y (L.sig x j r y₁) (L.sig x j r y₂) = L.sig x j r y := by
  refine congrArg (fun f => (⟨j, r, f, _⟩ : LSig h p V)) (funext fun i => ?_)
  split
  · next e => exact L.link_up x j i e
  · next e => exact L.link_up x j i ((c i).resolve_left e)
/-- Two sessions on slot j, on m₁ and m₂, and a signature on m. -/
noncomputable def twice (j : Nat) (m₁ m₂ m : In) : Adv h p w V In HX HY (Bool × In × LSig h p V) :=
  setup j fun pk => start j m₁ (turn j m₁ fun a => turn j m₁ fun b₁ => start j m₂ (turn j m₂ fun _ => turn j m₂ fun b₂ =>
    hash (L.pt pk (L.num j) (a .rand) m₁) fun y₁ => hash (L.pt pk (L.num j) (a .rand) m₂) fun y₂ =>
    hash (L.pt pk (L.num j) (a .rand) m) fun y => .ret (false, m, L.mix y₁ y₂ y (L.gather j y₁ a b₁) (L.gather j y₂ a b₂))))

section via
variable {β : Type} (K : α × List (Appr Bool In) → Adv h p w V In HX HY β) (l : List (Appr Bool In)) (j : Nat) (m : In)
theorem via_fail : ((Prog.fail : Adv h p w V In HX HY α).via note l).bind K = Prog.fail := congrArg (Prog.coin _) (funext fun e => nomatch e)
theorem via_setup (k) : ((setup j k).via note l).bind K = setup j fun pk => ((k pk).via note l).bind K := by
  simp only [setup, via, note, Prog.bind]; congr; funext _; congr; funext _; congr; funext _; congr; funext a
  split <;> first | rfl | exact via_fail K l
theorem via_start (k) : ((start j m k).via note l).bind K = start j m ((k.via note ((false, m, none) :: l)).bind K) := rfl
theorem via_turn (k) : ((turn j m k).via note l).bind K = turn j m fun v => ((k v).via note l).bind K := by
  simp only [turn, via, note, Prog.bind]; congr; funext a
  split <;> first | rfl | exact via_fail K l
theorem via_hash (y k) : ((hash y k).via note l).bind K = hash y fun v => ((k v).via note l).bind K := by
  simp only [hash, via, note, Prog.bind]; congr; funext a
  split <;> first | rfl | exact via_fail K l
end via
theorem E_key (o n uY x j r₀ ps lg al τ) (k : _ → Adv h p w V In HX HY α) (G) :
    ((Prog.ask (.inl (.key false)) k).run (L.stp o n uY) (ps, ((⟨L.cf x j r₀, lg, al⟩, L.sr x j r₀), τ))).E G =
    ((k (.inl (.key (some (.inl (L.root x)))))).run (L.stp o n uY) (ps, ((⟨L.cf x j r₀, lg, al⟩, L.sr x j r₀), τ))).E G := by
  simp [stp, real, scheme, sr, cf, Res.sys, Proto.on, Res.par, oracle, run, party, box, wrap, Prog.run, Prog.map, Prog.bind, Sec.pair, par, infos, opn, inR, HP.prog,
    read1, readAll, put, Cache.keep, Cache.val, BSt.Asked, Dist.map, preSrc, Sel.two, mkS, hbind, Sel.src, call]

/-- **The slots must be one-time.** If they are declared reusable, an adversary that only goes up the chains forges on a third
input whenever its digest is covered by the two digests that were signed on one leaf. -/
theorem reuse {j n : Nat} (hj : j < 2 ^ h) (hn : j < n) {m₁ m₂ m : In} (h12 : m₂ ≠ m₁) (h1 : m ≠ m₁) (h2 : m ≠ m₂)
    (hp : ∀ pk q r a b, L.pt pk q r a = L.pt pk q r b → a = b) (uY : List HY) (hs : L.seeds.mass = 1) (hr : L.rand.mass = 1) :
    ((unif uY).E fun y₁ => (unif uY).E fun y₂ => (unif uY).Pr fun y => decide (L.Covers y₁ y₂ y)) ≤
      forge Sec.pair false (vf L.verify) (L.real false n uY) (L.twice j m₁ m₂ m) := by
  have ne : ∀ {pk q r a b}, a ≠ b → L.pt pk q r a ≠ L.pt pk q r b := fun e z => e (hp _ _ _ _ _ z)
  unfold forge game twice
  simp only [via_setup, via_start, via_turn, via_hash]
  refine Rat.le_trans ?_ (le_of_eq' (L.E_setup false n uY j hj hn _ _).symm)
  have one : ∀ {γ : Type} (d : Dist γ) (c : Rat) (f : γ → Rat), d.mass = 1 → (∀ z, c ≤ f z) → c ≤ d.E f := fun d c f e z =>
    Rat.le_trans (le_of_eq' (by rw [E_const, e, Rat.one_mul])) (E_mono d z)
  refine one _ _ _ hs fun x => one _ _ _ hr fun r₀ => ?_
  have r1 : L.ov x j r₀ L.sel.first .rand = r₀ := rfl
  rw [L.E_start false n uY x j r₀ ?a (.inl rfl), if_neg nofun, E_adv0]
  case a => rfl
  dsimp only
  generalize hps : put _ false _ = ps₁
  obtain ⟨ps, lg, al, k, e⟩ := L.E_pair (α := Bool) false n uY x j r₀ (m := m₁) (ps := ps₁) (by simp [← hps, put]) _ _
  rw [e, E_lazy_none rfl]
  refine E_mono _ fun y₁ => ?_
  have nm : (L.prg false).name j m₂ ≠ (L.prg false).name j m₁ := fun z => h12 (Option.some.inj (Prod.mk.inj z).2)
  rw [L.E_start false n uY x j r₀ ?a (.inr rfl), if_neg nofun, E_adv0]
  case a => rw [k _ _ nm]; simp [← hps, put, nm]
  dsimp only
  generalize hps' : put _ false _ = ps₂
  obtain ⟨ps', lg', al', -, e'⟩ := L.E_pair (α := Bool) false n uY x j r₀ (m := m₂) (ps := ps₂) (by simp [← hps', put]) _ _
  rw [e', E_lazy_none (by simp [look, ne h12.symm])]
  refine E_mono _ fun y₂ => ?_
  dsimp only
  rw [r1, E_hashA, E_lazy_some (y := y₁) (by simp [look, ne h12]), E_hashA, E_lazy_some (y := y₂) (by simp [look]), E_hashA,
    E_lazy_none (by simp [look, ne h1.symm, ne h2.symm])]
  refine E_mono _ fun y => ?_
  have ns : ¬ Sec.pair.Signed false [(false, m₂, none), (false, m₁, none)] m := fun ⟨W, _, i, _, _, z⟩ => by
    simp [Approved, h1, h2] at z
  simp only [via, Prog.bind, E_key, if_neg ns, vf, ov, f_gather]
  by_cases c : L.Covers y₁ y₂ y
  · rw [f_rand, L.mix_sig c]
    refine Rat.le_trans ?_ (le_of_eq' (L.E_verify false n uY _ _ _ _ _ _ fun b => ind (id b)).symm)
    rw [E_lazy_some (y := y) (by simp [look, sig])]
    simp [L.top_sig x hj, show (L.sig x j r₀ y).j = j from rfl, hj, c]
  · simp only [c, decide_false, ind_false]; exact E_nonneg _ fun _ => ind_nonneg _
end Frm.Pre.Lms
