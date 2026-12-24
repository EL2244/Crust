import Sylvanite.Proof.Math.Tokens.HandlesA
import Sylvanite.Proof.Math.Tokens.HandlesB
import Sylvanite.Proof.Math.Tokens.VaultMain
import Sylvanite.Proof.Math.Tokens.VaultFn
import Sylvanite.Proof.Math.Tokens.IdealVault
/-! The game on byte strings is the game on handles over the real vault. -/
open ENNReal
namespace Sylvanite.Tok.Pub
open Final Final.Model Final.Scheme Client Vault
open Sylvanite.Comp hiding pure
variable {pd : ℕ → Bytes} {Γ Γ' : Ctx} {n : ℕ} {P : ℕ → Prop}

noncomputable def Obj.real (Γ : Ctx) (o : HObj pd) : BObj pd :=
  ⟨o.cfg, o.mem, o.pos.map Γ.f Γ.g, o.todo.map (·.map Γ.f Γ.g Γ.enc), o.wallet, o.key, o.opened⟩

def ObjOk (Γ : Ctx) (n : ℕ) (o : HObj pd) : Prop :=
  ConfigOk o.cfg ∧ match o.todo with
    | none => Γ.KeyInv o.mem o.key ∧ o.opened = [] ∧ o.pos = .idle
    | some a => Γ.Loc n o.wallet o.cfg o.key o.opened (o.mem, o.pos, a) ∧ a.ends = false

def ObjsRel (Γ : Ctx) (P : ℕ → Prop) (l : List (BObj pd)) (l' : List (HObj pd)) : Prop :=
  l.length = l'.length ∧ ∀ n o, P n → l'[n]? = some o → ObjOk Γ n o ∧ l[n]? = some (o.real Γ)

def HdrRel (Γ : Ctx) (l : List (Option Bytes)) (l' : List (Option HCred)) : Prop :=
  l.length = l'.length ∧ ∀ j : ℕ, l[j]?.join = l'[j]?.join.map (fun x => (x.map Γ.f Γ.g).header) ∧
    ∀ x, l'[j]?.join = some x → Γ.Good x ∧ Γ.Holds (.hdr j) x.inp.nonce

structure Mid (Γ : Ctx) (P : ℕ → Prop) (wB : BWorld pd) (wH : HWorld pd) : Prop where
  ok : Γ.Ok
  refsH : wH.1.refs = Γ.refs
  refsB : wB.refs = Γ.refs
  walH : wH.1.wallets = Γ.wallets
  walB : ∀ w, wB.wallets w = Γ.enc (Γ.wallets w)
  cnt : wH.2 = Γ.v.live.length
  loadsH : wH.1.loads = Γ.v.refs.length
  loadsB : wB.loads = Γ.v.refs.length
  startsH : wH.1.starts = Γ.v.sess.length
  startsB : wB.starts = Γ.v.sess.length
  hdr : HdrRel Γ wB.headers wH.1.headers
  objs : ObjsRel Γ P wB.objs wH.1.objs

theorem map_congr {x : HCred} (g : Γ.Good x) (h1 : Γ'.f x.inp.nonce = Γ.f x.inp.nonce)
    (h2 : Γ'.g x.inp.nonce = Γ.g x.inp.nonce) : x.map Γ'.f Γ'.g = x.map Γ.f Γ.g := by
  simp [Cred.map, Inp.map, g.auth, h1, h2]

theorem ObjOk.keep {o : HObj pd} (h : ObjOk Γ n o) (k : Keeps n Γ Γ') : ObjOk Γ' n o ∧ o.real Γ' = o.real Γ := by
  obtain ⟨cfg, mem, pos, _ | a, wal, key, op⟩ := o
  · obtain ⟨h1, h2, h3, rfl⟩ := h
    exact ⟨⟨h1, k.keyInv h2, h3, rfl⟩, rfl⟩
  · obtain ⟨h1, h2, h3⟩ := h
    obtain ⟨h4, h5⟩ := k.loc h2
    simp only [Ctx.real, Next.map, Prod.mk.injEq] at h5
    exact ⟨⟨h1, h4, h3⟩, by simp [Obj.real, h5.2.1, h5.2.2]⟩

theorem ObjsRel.keep {l l'} (h : ObjsRel (pd := pd) Γ P l l') (k : ∀ n, P n → Keeps n Γ Γ') : ObjsRel Γ' P l l' :=
  ⟨h.1, fun n o hp ho => by
    obtain ⟨a, b⟩ := h.2 n o hp ho
    obtain ⟨c, d⟩ := a.keep (k n hp)
    exact ⟨c, d ▸ b⟩⟩

theorem ObjsRel.weaken {l l'} (h : ObjsRel (pd := pd) Γ (fun _ => True) l l') : ObjsRel Γ P l l' :=
  ⟨h.1, fun n o _ => h.2 n o trivial⟩

theorem HdrRel.keep {l l'} (h : HdrRel Γ l l') (k : Keeps n Γ Γ')
    (e : ∀ j i, Γ.Holds (.hdr j) i → Γ'.Holds (.hdr j) i) : HdrRel Γ' l l' :=
  ⟨h.1, fun j => ⟨by
    rw [(h.2 j).1]
    cases hx : l'[j]?.join with
    | none => rfl
    | some x =>
      have g := ((h.2 j).2 x hx).1
      simp [map_congr g (k.good x g).2.1 (k.good x g).2.2],
    fun x hx => ⟨(k.good x ((h.2 j).2 x hx).1).1, e _ _ ((h.2 j).2 x hx).2⟩⟩⟩

theorem see_real (a : Action ℕ ℕ HW) : seeB (a.map Γ.f Γ.g Γ.enc) = seeH a := by
  cases a <;> simp [seeH, seeB, Action.map, Action.bytes, redact]

theorem ends_map {N A W N' A' W'} (f : N → N') (g : A → A') (h : W → W') (a : Action N A W) :
    (a.map f g h).ends = a.ends := by cases a <;> rfl

theorem loc_ends {wal c key opened} {x : HNext pd} (h : Γ.Loc n wal c key opened x) (e : x.2.2.ends = true) :
    x.2.1 = .idle := by
  obtain ⟨m, pos, a⟩ := x
  have h := h.2
  cases pos <;> try rfl
  all_goals cases a <;> simp_all [Ctx.AtOk, Action.ends, Ext]

theorem join_append {α} (l : List (Option α)) (x : Option α) (j : ℕ) :
    (l ++ [x])[j]?.join = if j = l.length then x else l[j]?.join := by
  rcases lt_trichotomy j l.length with h | h | h
  · simp [List.getElem?_append_left h, h.ne]
  · simp [h]
  · rw [if_neg h.ne', List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none h.le]

theorem join_set {α} (l : List (Option α)) (i j : ℕ) : (l.set i none)[j]?.join = if j = i then none else l[j]?.join := by
  rw [List.getElem?_set]; split_ifs <;> simp_all

theorem objs_set {l l'} (h : ObjsRel (pd := pd) Γ (· ≠ n) l l') {o} (ho : ObjOk Γ n o) :
    ObjsRel Γ (fun _ => True) (l.set n (o.real Γ)) (l'.set n o) := by
  refine ⟨by simp [h.1], fun n' o' _ e => ?_⟩
  by_cases c : n = n'
  · subst c
    rw [List.getElem?_set_self'] at e ⊢
    have : n < l'.length := by
      by_contra hn; simp [List.getElem?_eq_none (not_lt.1 hn)] at e
    rw [List.getElem?_eq_getElem this] at e
    rw [List.getElem?_eq_getElem (h.1 ▸ this)]
    cases e; exact ⟨ho, rfl⟩
  · rw [List.getElem?_set_ne c] at e ⊢
    exact h.2 n' o' (Ne.symm c) e

theorem enter_rel {wB : BWorld pd} {wH : HWorld pd} (h : Mid Γ (· ≠ n) wB wH) {oB : BObj pd} {o : HObj pd}
    (hc : ConfigOk o.cfg) {x : HNext pd} (hx : Γ.Loc n o.wallet o.cfg o.key o.opened x)
    (e : oB.cfg = o.cfg ∧ oB.wallet = o.wallet ∧ oB.key = o.key ∧ oB.opened = o.opened) :
    (enter seeB Cred.header wB n oB (Γ.real x)).1 = (enter seeH id wH.1 n o x).1 ∧
      ∃ Γ', Γ'.v = Γ.v ∧ Mid Γ' (fun _ => True) (enter seeB Cred.header wB n oB (Γ.real x)).2
        ((enter seeH id wH.1 n o x).2, wH.2) := by
  obtain ⟨m, pos, a⟩ := x
  obtain ⟨cfg, m', pos', td, wal, key, op⟩ := oB
  obtain ⟨rfl, rfl, rfl, rfl⟩ := e
  refine ⟨congrArg some (see_real a), ?_⟩
  have obj : ∀ Γ', Γ'.KeyInv m o.key → (a.ends = false → Γ' = Γ) → ObjOk Γ' n { o with
      mem := m, pos := pos, todo := if a.ends then none else some a, opened := if a.ends then [] else o.opened } := by
    intro Γ' k e
    refine ⟨hc, ?_⟩
    cases ha : a.ends
    · cases e ha; exact ⟨hx, ha⟩
    · exact ⟨k, rfl, loc_ends hx ha⟩
  by_cases ha : ∃ y, a = .header y
  · obtain ⟨y, rfl⟩ := ha
    cases (loc_ends hx rfl : pos = .idle)
    obtain ⟨g, own⟩ := (hx.2.2 y rfl).2 y (by simp)
    obtain ⟨ok, k, h1, h2⟩ := move_ok h.ok own wH.1.headers.length
    have k1 := k (n + 1) (by omega)
    refine ⟨{ Γ with loc := Function.update Γ.loc y.inp.nonce (.hdr wH.1.headers.length) }, rfl, ok, h.refsH, h.refsB, h.walH, h.walB, h.cnt, h.loadsH, h.loadsB, h.startsH, h.startsB, ?_, ?_⟩
    · obtain ⟨a1, a2⟩ := h.hdr.keep k1 h2
      refine ⟨by simp [enter, Ctx.real, Next.map, Action.map, a1], fun j => ?_⟩
      simp only [enter, Ctx.real, Next.map, Action.map, join_append, a1]
      split_ifs with c
      · subst c; exact ⟨rfl, fun x hx => by cases hx; exact ⟨(k1.good _ g).1, h1⟩⟩
      · exact a2 j
    · exact objs_set (h.objs.keep k) (obj _ (k1.keyInv hx.1) (by simp [Action.ends]))
  · refine ⟨Γ, rfl, h.ok, h.refsH, h.refsB, h.walH, h.walB, h.cnt, h.loadsH, h.loadsB, h.startsH, h.startsB, ?_, ?_⟩
    · cases a <;> first | exact absurd ⟨_, rfl⟩ ha | simpa [enter, Ctx.real, Next.map, Action.map] using h.hdr
    · have := objs_set h.objs (obj Γ hx.1 fun _ => rfl)
      convert this using 2
      · cases ha : a.ends <;> simp [enter, Obj.real, Ctx.real, Next.map, ends_map, ha]
      · rfl

theorem Mid.next {wB wB' : BWorld pd} {wH wH' : HWorld pd} (h : Mid Γ (fun _ => True) wB wH) (ok : Γ'.Ok)
    (k : ∀ n' ≠ n, Keeps n' Γ Γ') (hd : ∀ j i, Γ.Holds (.hdr j) i → Γ'.Holds (.hdr j) i)
    (e1 : wB'.headers = wB.headers) (e2 : wH'.1.headers = wH.1.headers) (e3 : wB'.objs = wB.objs)
    (e4 : wH'.1.objs = wH.1.objs) (refsH : wH'.1.refs = Γ'.refs) (refsB : wB'.refs = Γ'.refs)
    (walH : wH'.1.wallets = Γ'.wallets) (walB : ∀ w, wB'.wallets w = Γ'.enc (Γ'.wallets w))
    (cnt : wH'.2 = Γ'.v.live.length) (loadsH : wH'.1.loads = Γ'.v.refs.length) (loadsB : wB'.loads = Γ'.v.refs.length)
    (startsH : wH'.1.starts = Γ'.v.sess.length) (startsB : wB'.starts = Γ'.v.sess.length) :
    Mid Γ' (· ≠ n) wB' wH' :=
  ⟨ok, refsH, refsB, walH, walB, cnt, loadsH, loadsB, startsH, startsB,
    e1 ▸ e2 ▸ h.hdr.keep (k (n + 1) (by omega)) hd, e3 ▸ e4 ▸ h.objs.weaken.keep k⟩

theorem Mid.weaken {wB : BWorld pd} {wH : HWorld pd} (h : Mid Γ (fun _ => True) wB wH) : Mid Γ P wB wH :=
  { h with objs := h.objs.weaken }

/-- A change of the vault's bookkeeping only. -/
theorem grow (ok : Γ.Ok) (v : V) (refs : List Bytes) (h1 : v.ν = Γ.v.ν) (h2 : v.live = Γ.v.live)
    (h3 : v.recs = Γ.v.recs) (h4 : Γ.v.refs <+: v.refs) (h5 : Γ.v.sess <+: v.sess) (h6 : Γ.refs ⊆ refs) :
    let Γ' : Ctx := { Γ with v := v, refs := refs }
    Γ'.Ok ∧ (∀ n, Keeps n Γ Γ') ∧ ∀ p i, Γ.Holds p i → Γ'.Holds p i := by
  intro Γ'
  have g : ∀ x, Γ.Good x → Γ'.Good x := fun x h =>
    { h with lt := h2 ▸ h.lt, recs := let ⟨r, a, b⟩ := h.recs; ⟨r, h6 a, h3 ▸ b⟩ }
  have o : ∀ p i, Γ.Holds p i → Γ'.Holds p i := fun p i h => ⟨h.1, h2 ▸ h.2⟩
  refine ⟨⟨h1 ▸ h2 ▸ ok.len, h2 ▸ ok.f, h1 ▸ h2 ▸ ok.ν, h2 ▸ h3 ▸ ok.recs, fun w => ?_⟩, fun n =>
    ⟨fun x h => ⟨g x h, rfl, rfl⟩, fun i h => ⟨o _ _ h, congrFun h3 i, rfl, rfl⟩, h4, h6, h5, fun _ _ h => h⟩, o⟩
  obtain ⟨a, b, c⟩ := ok.wal w
  exact ⟨{ a with good := fun x hx => g x (a.good x hx) }, b, fun x hx => o _ _ (c x hx)⟩

theorem typed_failed {L} (p : At L Bytes Bytes) (e) : (BEvent.failed e).typed p = .failed e := by cases p <;> rfl
theorem typed_flag {L} (p : At L Bytes Bytes) (e) : (BEvent.flag e).typed p = .flag e := by cases p <;> rfl

theorem step_real (c : Config (lib pd)) (m pos) (ev : HEvent) :
    step c m (pos.map Γ.f Γ.g) (ev.map Γ.f Γ.g Γ.enc) = Γ.real (step c m pos ev) := (map_step ..).symm

variable {Q : Type} {R : Q → Type} {Leak : Type} (S : Scheme Q R Leak) {M : Model Q R} {U : ℕ} {ρ : Type}

/-- Two programs with related results and the same effect on the model. -/
def PRel {α β} (Φ : α → β → Prop) (c : M.Prog α) (c' : M.Prog β) : Prop :=
  ∀ t, Lift (fun o o' => Φ o.1 o'.1 ∧ o.2 = o'.2) 0 (c.run M.step t) (c'.run M.step t)

section
variable {α β γ δ : Type} {Φ : α → β → Prop}
theorem PRel.pure {a b} (h : Φ a b) : PRel (M := M) Φ (.pure a) (.pure b) := fun _ => Lift.pure ⟨h, rfl⟩
theorem PRel.bind {Ψ : γ → δ → Prop} {c : M.Prog γ} {c' : M.Prog δ} {k k'} (h : PRel Ψ c c')
    (hk : ∀ x y, Ψ x y → PRel Φ (k x) (k' y)) : PRel Φ (c >>= k) (c' >>= k') := fun t => by
  rw [run_bind, run_bind]
  simpa using (h t).bind fun a _ b _ e => e.2 ▸ hk _ _ e.1 a.2
theorem PRel.same (c : M.Prog γ) {k k'} (hk : ∀ x, PRel Φ (k x) (k' x)) : PRel Φ (c >>= k) (c >>= k') :=
  PRel.bind (Ψ := Eq) (fun _ => Lift.refl _ fun _ _ => ⟨rfl, rfl⟩) fun x _ e => e ▸ hk x
theorem PRel.coin (p : PMF γ) (u : γ → δ) {k k'} (hk : ∀ x, PRel Φ (k x) (k' (u x))) :
    PRel (M := M) Φ (coin p >>= k) (coin (p.map u) >>= k') := fun t => by
  simp only [coin_bind, run_sample, PMF.bind_map]
  exact Lift.bind_same _ fun x _ => hk x t
end

def Out (n : ℕ) (x : (List Leak × BEvent × BWorld pd × BObj pd) × ρ)
    (y : (List Leak × HEvent × HWorld pd × HObj pd) × V × ρ) : Prop :=
  let oB := x.1.2.2.2
  let o := y.1.2.2.2
  x.2 = y.2.2 ∧ x.1.1 = y.1.1 ∧ ConfigOk o.cfg ∧
    (oB.cfg = o.cfg ∧ oB.wallet = o.wallet ∧ oB.key = o.key ∧ oB.opened = o.opened) ∧
    ∃ Γ', Γ'.v = y.2.1 ∧ Mid Γ' (· ≠ n) x.1.2.2.1 y.1.2.2.1 ∧
      Γ'.Loc n o.wallet o.cfg o.key o.opened (step o.cfg o.mem o.pos y.1.2.1) ∧
      step oB.cfg oB.mem oB.pos (x.1.2.1.typed oB.pos) = Γ'.real (step o.cfg o.mem o.pos y.1.2.1)

abbrev Party (Q : Type) (R : Q → Type) (Leak ρ : Type) := ∀ q : Cli (List Bytes), ρ → Comp Q R (q.Ans Leak × ρ)
abbrev gC (cli : Party Q R Leak ρ) : ∀ q : Cli (List Bytes), ρ → M.Prog (q.Ans Leak × ρ) := fun q s => hon (cli q s)
noncomputable abbrev gV (cli : Party Q R Leak ρ) (b : Bool) : ∀ q : VQ, V × ρ → M.Prog (q.Ans Leak × V × ρ) :=
  fun q s => hon (eager S (leftOf cli) id false ⊤ b q s)

theorem keyFail {wB : BWorld pd} {wH : HWorld pd} (h : Mid Γ (fun _ => True) wB wH) {o : HObj pd} {a}
    (hc : ConfigOk o.cfg) (hl : Γ.Loc n o.wallet o.cfg o.key o.opened (o.mem, o.pos, a)) (ha : a.ends = false)
    (hs : ∀ Γ' : Ctx, ∀ t x u, (o.pos = .refundRead t (.show x) u ∨ o.pos = .refundSwap t (.show x) u) → Γ'.Got n [x])
    (vl) (l : List Leak) (cl : ρ) :
    Out n ((l, failedB, { wB with loads := wB.loads + 1 }, o.real Γ), cl)
      ((l, lift failedB, ({ wH.1 with loads := wH.1.loads + 1 }, wH.2), o),
        { Γ.v with refs := Γ.v.refs ++ [none], valid := vl }, cl) := by
  obtain ⟨ok, kp, hd⟩ := grow h.ok { Γ.v with refs := Γ.v.refs ++ [none], valid := vl } Γ.refs rfl rfl rfl
    (List.prefix_append ..) (List.prefix_refl _) (List.Subset.refl _)
  exact ⟨rfl, rfl, hc, ⟨rfl, rfl, rfl, rfl⟩, _, rfl,
    h.next ok (fun n _ => kp n) (fun _ => hd _) rfl rfl rfl rfl h.refsH h.refsB h.walH h.walB h.cnt
      (by simp [h.loadsH]) (by simp [h.loadsB]) h.startsH h.startsB,
    loc_failed hc hl ha _ ((kp n).keyInv hl.1) (fun _ _ => rfl) (hs _),
    (congrArg _ (typed_failed ..)).trans (step_real _ _ _ (.failed _))⟩

theorem keyOk {wB : BWorld pd} {wH : HWorld pd} (h : Mid Γ (fun _ => True) wB wH) {o : HObj pd} {a ref d}
    (hc : ConfigOk o.cfg) (ha : a = .validate ref d ∨ a = .load ref d)
    (hl : Γ.Loc n o.wallet o.cfg o.key o.opened (o.mem, o.pos, a)) (vl) (l : List Leak) (cl : ρ) (ev : BEvent) :
    Out n ((l, ev, { wB with loads := wB.loads + 1, refs := ref :: wB.refs },
        { o.real Γ with key := some (wB.loads + 1 - 1) }), cl)
      ((l, lift ev, ({ wH.1 with loads := wH.1.loads + 1, refs := ref :: wH.1.refs }, wH.2),
        { o with key := some (wH.1.loads + 1 - 1) }), { Γ.v with refs := Γ.v.refs ++ [some ref], valid := vl }, cl) := by
  obtain ⟨ok, kp, hd⟩ := grow h.ok { Γ.v with refs := Γ.v.refs ++ [some ref], valid := vl } (ref :: Γ.refs) rfl rfl rfl
    (List.prefix_append ..) (List.prefix_refl _) (List.subset_cons_self ..)
  obtain ⟨-, a2, a3⟩ := loc_key
    (Γ' := { Γ with v := { Γ.v with refs := Γ.v.refs ++ [some ref], valid := vl }, refs := ref :: Γ.refs })
    (k := wH.1.loads + 1 - 1) hc ha hl (by simp [h.loadsH]) (by simp) ev
  exact ⟨rfl, rfl, hc, ⟨rfl, rfl, by simp [h.loadsH, h.loadsB], rfl⟩, _, rfl,
    h.next ok (fun n _ => kp n) (fun _ => hd _) rfl rfl rfl rfl (by simp [h.refsH]) (by simp [h.refsB]) h.walH h.walB
      h.cnt (by simp [h.loadsH]) (by simp [h.loadsB]) h.startsH h.startsB, a2, a3 ..⟩

def Perf (U : ℕ) (lim : Party Q R Leak ρ) (b : Bool) (Γ : Ctx) (n : ℕ) (wB : BWorld pd) (wH : HWorld pd) (o : HObj pd)
    (M : Model Q R) (a : Action ℕ ℕ HW) : Prop :=
  ∀ ev fault (cl : ρ),
    PRel (Out n) (drive (gC lim) (performB U wB (o.real Γ) ev fault (Action.map Γ.f Γ.g Γ.enc a).bytes) cl)
      (drive (gV (M := M) S lim b) (performH U wH o ev fault a) (Γ.v, cl))

theorem noshow {o : HObj pd} {a} (hl : Γ.Loc n o.wallet o.cfg o.key o.opened (o.mem, o.pos, a)) (e : ¬ Ext a)
    (Γ' : Ctx) (t x u) : (o.pos = .refundRead t (.show x) u ∨ o.pos = .refundSwap t (.show x) u) → Γ'.Got n [x] := by
  rintro (p | p) <;> exact absurd (p ▸ hl.2 :).1 e

section
variable (hU : 2 ^ 24 ≤ U) {lim : Party Q R Leak ρ} {b : Bool} {wB : BWorld pd} {wH : HWorld pd} (h : Mid Γ (fun _ => True) wB wH)
  {o : HObj pd} (hc : ConfigOk o.cfg)
include hU h hc

theorem perf_readW  (hl : Γ.Loc n o.wallet o.cfg o.key o.opened (o.mem, o.pos, .readW)) :
    Perf S U lim b Γ n wB wH o M .readW := by
  intro ev fault cl
  refine .pure ⟨rfl, rfl, hc, ⟨rfl, rfl, rfl, rfl⟩, Γ, rfl, h.weaken, ?_⟩
  cases fault with
  | some _ => exact ⟨loc_failed hc hl rfl _ hl.1 (fun _ _ => rfl) (noshow hl id _),
      (congrArg _ (typed_failed ..)).trans (step_real _ _ _ (.failed _))⟩
  | none =>
    obtain ⟨a1, a2, a3⟩ := loc_read hc h.ok hl
    have : ofBytes U (some (Γ.enc (Γ.wallets o.wallet))) = .bytes (Γ.enc (Γ.wallets o.wallet)) := by
      simp [ofBytes, Option.filter, a2.trans hU]
    simp only [Obj.real, h.walB, h.walH, this, a3, step_real]
    exact ⟨a1, by simp [this, a3, step_real]⟩

theorem perf_swapW {old new} (hl : Γ.Loc n o.wallet o.cfg o.key o.opened (o.mem, o.pos, (.swapW old new))) :
    Perf S U lim b Γ n wB wH o M (.swapW old new) := by
  intro ev fault cl
  obtain ⟨e1, e2⟩ := enc_eq_iff h.ok hl
  refine .pure ?_
  simp only [Obj.real, h.walB, h.walH, e1, e2, ne_eq, not_true, if_false]
  by_cases hit : Γ.wallets o.wallet = old ∧ fault ≠ some false
  · obtain ⟨rfl, hf⟩ := hit
    obtain ⟨loc, ok, k, hd, l⟩ := loc_hit hc h.ok hl
    simp only [decide_true, Bool.true_and, bne_iff_ne, hf, not_false_eq_true, ne_eq, if_true]
    refine ⟨rfl, rfl, hc, ⟨rfl, rfl, rfl, rfl⟩, _, (by rfl), h.next ok k hd rfl rfl rfl rfl h.refsH h.refsB rfl
      (fun w => ?_) h.cnt h.loadsH h.loadsB h.startsH h.startsB, ?_⟩
    · by_cases c : w = o.wallet
      · subst c; simp [Ctx.enc]
      · simp [Function.update_of_ne c, h.walB, Ctx.enc]
    · cases fault with
      | some _ => exact ⟨loc_failed hc hl rfl _ hl.1 (fun _ _ => rfl) (noshow hl id _),
          (congrArg _ (typed_failed ..)).trans (step_real _ _ _ (.failed _))⟩
      | none => exact ⟨l, (congrArg _ (typed_flag ..)).trans (step_real _ _ _ (.flag _))⟩
  · have hit' : ¬ (decide (Γ.wallets o.wallet = old) && fault != some false) = true := by simpa using hit
    simp only [if_neg hit']
    refine ⟨rfl, rfl, hc, ⟨rfl, rfl, rfl, rfl⟩, Γ, rfl, h.weaken, ?_⟩
    cases fault with
    | some _ => exact ⟨loc_failed hc hl rfl _ hl.1 (fun _ _ => rfl) (noshow hl id _),
        (congrArg _ (typed_failed ..)).trans (step_real _ _ _ (.failed _))⟩
    | none =>
      have : ¬ Γ.wallets o.wallet = old := by simpa using hit
      simp only [this, decide_false]
      exact ⟨loc_miss hc hl, (congrArg _ (typed_flag ..)).trans (step_real _ _ _ (.flag _))⟩

theorem perf_random {k} (hl : Γ.Loc n o.wallet o.cfg o.key o.opened (o.mem, o.pos, (.random k))) :
    Perf S U lim b Γ n wB wH o M (.random k) := by
  intro ev fault cl
  rcases fault with _ | fault
  swap
  · exact .pure ⟨rfl, rfl, hc, ⟨rfl, rfl, rfl, rfl⟩, Γ, rfl, h.weaken,
      loc_failed hc hl rfl _ hl.1 (fun _ _ => rfl) (noshow hl id _),
      (congrArg _ (typed_failed ..)).trans (step_real _ _ _ (.failed _))⟩
  simp only [Action.map, Action.bytes, performB, performH, Option.isSome_none, Bool.false_eq_true, if_false, map_def, drive_bind, drive_coin, drive_call, gC, gV, 
    eager, hon_bind, hon_coin, bind_assoc', pure_bind', hon_pure, drive_pure, ← draw_chunks]
  refine .coin _ _ fun x => .pure ?_
  have hx := draw_support _ (chunks (List.ofFn x)) (by
    rw [← draw_chunks]; exact (PMF.mem_support_map_iff ..).2 ⟨x, PMF.mem_support_uniformOfFintype _, rfl⟩)
  obtain ⟨f, loc, ok, kp, hd, e1, e2, ⟨p, e, e3⟩, l⟩ := loc_alloc hc h.ok hl _ (by simpa using hx.1) hx.2
  refine ⟨rfl, rfl, hc, ⟨rfl, rfl, rfl, rfl⟩, _, (by rfl), h.next ok (fun n _ => kp n) hd rfl rfl rfl rfl h.refsH h.refsB
    h.walH (fun w => (h.walB w).trans ((kp n).enc (h.ok.wal w).1.good).symm) (by simp [h.cnt]) h.loadsH h.loadsB
    h.startsH h.startsB, h.cnt ▸ l, ?_⟩
  have : ofBytes U (some (List.ofFn x)) = .bytes (List.ofFn x) := by
    have : 32 * k ≤ U := by omega
    simp [ofBytes, Option.filter, this]
  rw [← step_real]
  simp [Obj.real, this, e3, At.map, BEvent.typed, BEvent.nonces, Event.map, h.cnt, e1]

theorem perf_validate {ref pk} (hl : Γ.Loc n o.wallet o.cfg o.key o.opened (o.mem, o.pos, (.validate ref pk))) :
    Perf S U lim b Γ n wB wH o M (.validate ref pk) := by
  intro ev fault cl
  simp only [Action.map, Action.bytes, performB, performH, map_def, drive_bind, drive_call, gC, gV, 
    eager, load, leftOf, hon_bind, bind_assoc', pure_bind', hon_pure, if_true]
  refine .same _ ?_
  rintro ⟨⟨l, _ | r⟩, cl'⟩
  · exact .pure (keyFail h hc hl rfl (noshow hl id) _ l cl')
  · exact .pure (keyOk h hc (.inl rfl) hl _ l cl' ev)

theorem perf_load {ref sh} (hl : Γ.Loc n o.wallet o.cfg o.key o.opened (o.mem, o.pos, (.load ref sh))) :
    Perf S U lim b Γ n wB wH o M (.load ref sh) := by
  intro ev fault cl
  simp only [Action.map, Action.bytes, performB, performH, map_def, drive_bind, drive_call, gC, gV, 
    eager, load, leftOf, hon_bind, bind_assoc', pure_bind', hon_pure]
  refine .same _ ?_
  rintro ⟨⟨l, _ | r⟩, cl'⟩
  · exact .pure (keyFail h hc hl rfl (noshow hl id) _ l cl')
  · exact .pure (keyOk h hc (.inr rfl) hl _ l cl' (.flag true))

theorem perf_blind {xs tag} (hl : Γ.Loc n o.wallet o.cfg o.key o.opened (o.mem, o.pos, (.blind xs tag))) :
    Perf S U lim b Γ n wB wH o M (.blind xs tag) := by
  intro ev fault cl
  rcases fault with _ | fault
  swap
  · exact .pure ⟨rfl, rfl, hc, ⟨rfl, rfl, rfl, rfl⟩, Γ, rfl, h.weaken,
      loc_failed hc hl rfl _ hl.1 (fun _ _ => rfl) (noshow hl id _),
      (congrArg _ (typed_failed ..)).trans (step_real _ _ _ (.failed _))⟩
  obtain ⟨k, ref, e1, e2, e3, e4, e5⟩ := loc_blind hc h.ok hl
  simp only [Action.map, Action.bytes, performB, performH, Option.isSome_none, Bool.false_eq_true, if_false, Obj.real, e1, map_def, drive_bind, drive_call, gC, gV, 
    eager, Vault.start, e2, if_pos e3, ← e4, leftOf, hon_bind, bind_assoc', pure_bind', hon_pure]
  refine .same _ ?_
  rintro ⟨⟨l, r⟩, cl'⟩
  obtain ⟨ok, kp, hd⟩ := grow h.ok { Γ.v with sess := Γ.v.sess ++ [⟨ref, tag, xs, r.isSome⟩] } Γ.refs rfl rfl rfl
    (List.prefix_refl _) (List.prefix_append ..) (List.Subset.refl _)
  refine .pure ⟨rfl, rfl, hc, ⟨rfl, rfl, rfl, by simp [h.startsB, h.startsH]⟩, _, (by rfl),
    h.next ok (fun n _ => kp n) (fun _ => hd _) rfl rfl rfl rfl h.refsH h.refsB h.walH h.walB h.cnt h.loadsH h.loadsB
      (by simp [h.startsH]) (by simp [h.startsB]), ?_⟩
  simp only [ofBytes, h.startsH, ← e1]
  cases r.filter (·.length ≤ U) with
  | none => exact ⟨loc_failed hc hl rfl _ ((kp n).keyInv hl.1) (fun e => absurd rfl e) (noshow hl id _),
      (congrArg _ (typed_failed ..)).trans (step_real _ _ _ (.failed _))⟩
  | some x => exact ⟨(e5 _ x).1, (congrArg _ (e5 true x).2).trans (step_real _ _ _ (.bytes _))⟩

theorem perf_finalize {r} (hl : Γ.Loc n o.wallet o.cfg o.key o.opened (o.mem, o.pos, (.finalize r))) :
    Perf S U lim b Γ n wB wH o M (.finalize r) := by
  intro ev fault cl
  obtain ⟨cfg, mem, pos, td, wal, key, _ | ⟨j, rest⟩⟩ := o
  · exact .pure ⟨rfl, rfl, hc, ⟨rfl, rfl, rfl, rfl⟩, Γ, rfl, h.weaken,
      loc_failed hc hl rfl _ hl.1 (fun _ _ => rfl) (noshow hl id _),
      (congrArg _ (typed_failed ..)).trans (step_real _ _ _ (.failed _))⟩
  obtain ⟨s, p, e, ns, au, parts, i, e1, rfl, e3⟩ := loc_finalize hc h.ok hl
  simp only [Action.map, Action.bytes, performB, performH, Obj.real, map_def, drive_bind, drive_call, gC, gV, 
    eager, Vault.finish, e1, top_le_iff, ENat.natCast_ne_top, and_false, if_false, leftOf, hon_bind, bind_assoc',
    pure_bind', hon_pure, Bool.false_eq_true]
  refine .same _ ?_
  rintro ⟨⟨l, _ | ys⟩, cl'⟩
  · obtain ⟨ok, kp, hd⟩ := grow h.ok { Γ.v with rej := Γ.v.rej + if s.alive ∧ True then 1 else 0 } Γ.refs rfl rfl rfl
      (List.prefix_refl _) (List.prefix_refl _) (List.Subset.refl _)
    exact .pure ⟨rfl, rfl, hc, ⟨rfl, rfl, rfl, rfl⟩, _, by simp,
      h.next ok (fun n _ => kp n) (fun _ => hd _) rfl rfl rfl rfl h.refsH h.refsB h.walH h.walB h.cnt h.loadsH h.loadsB
        h.startsH h.startsB, loc_failed hc hl rfl _ hl.1 (fun _ e => absurd rfl e) (noshow hl id _), rfl⟩
  · obtain ⟨g, ok, kp, gd, fin⟩ := e3 ys Γ.v.rej
    refine .pure ⟨rfl, rfl, hc, ⟨rfl, rfl, rfl, rfl⟩, _, by simp,
      h.next ok kp (fun _ _ e => e) rfl rfl rfl rfl h.refsH h.refsB h.walH
        (fun w => (h.walB w).trans ((kp (n + 1) (by omega)).enc (h.ok.wal w).1.good).symm) h.cnt h.loadsH h.loadsB
        h.startsH h.startsB, ?_⟩
    have fl := fun e => loc_failed (Γ' := { Γ with v := { Γ.v with recs := Γ.v.note s ys, rej := Γ.v.rej }, g := g })
      (opened' := rest) hc hl rfl e hl.1 (fun _ e => absurd rfl e) (noshow hl id _)
    by_cases c1 : ∀ y ∈ ys, y.length = num(digestBytes)
    · by_cases c2 : ys.length ≤ U
      · by_cases c3 : ys.length = cfg.kind.outputs
        · have := fin c1 c3
          simpa [eq_true c1, c2, c3, c3 ▸ c2, Option.filter, BEvent.typed, BEvent.plain, At.map] using this
        · have := fl .malformed
          simp only [Option.bind_some, if_pos c1, Option.filter, c2, decide_true, if_true, Option.map_some,
            Option.getD_some, if_neg c3, and_true, eq_true c1]
          exact ⟨this, by simp [Client.step, At.map, BEvent.typed, BEvent.plain, c3, Event.err, Ctx.real]⟩
      · have := fl (.oprf 0)
        simp only [Option.bind_some, if_pos c1, Option.filter, c2, decide_false, and_false, Bool.false_eq_true, if_false]
        exact ⟨this, rfl⟩
    · have := fl (.oprf 0)
      simp only [Option.bind_some, if_neg c1, Option.filter, c1, false_and, decide_false, Bool.false_eq_true, if_false]
      exact ⟨this, rfl⟩

theorem perform_rel {a} (hl : Γ.Loc n o.wallet o.cfg o.key o.opened (o.mem, o.pos, a)) (ha : a.ends = false) :
    Perf S U lim b Γ n wB wH o M a := by
  have ext : Ext a → ∀ ev (cl : ρ), Out (Leak := Leak) n (([], ev, wB, o.real Γ), cl) (([], lift ev, wH, o), Γ.v, cl) := fun e ev _ =>
    ⟨rfl, rfl, hc, ⟨rfl, rfl, rfl, rfl⟩, Γ, rfl, h.weaken, loc_ext hc hl e ev⟩
  cases a with
  | read r | swap r old new =>
    have : r ≠ 2 := by have := hl.2; revert this; cases o.pos <;> simp +contextual [Ctx.AtOk, Ext, Action.ends]
    intro ev fault cl
    simp only [Action.map, Action.bytes, performB, performH, if_pos this]
    exact .pure (ext this ..)
  | list | get | post | «seal» | check => exact fun _ _ _ => .pure (ext trivial ..)
  | header | count | fail => cases ha
  | readW => exact perf_readW S hU h hc hl
  | swapW => exact perf_swapW S hU h hc hl
  | random => exact perf_random S hU h hc hl
  | validate => exact perf_validate S hU h hc hl
  | load => exact perf_load S hU h hc hl
  | blind => exact perf_blind S hU h hc hl
  | finalize => exact perf_finalize S hU h hc hl
end

def Rel (x : BWorld pd × ρ) (y : HWorld pd × V × ρ) : Prop :=
  x.2 = y.2.2 ∧ ∃ Γ : Ctx, Γ.v = y.2.1 ∧ Mid Γ (fun _ => True) x.1 y.1

theorem hidden_of {x : HCred} {j} (ok : Γ.Ok) (g : Γ.Good x) (h : Γ.Holds (.hdr j) x.inp.nonce) :
    ∃ ref ∈ Γ.refs, sha256 ref = x.inp.keyId ∧ Γ.v.hidden x.inp.nonce = some ⟨ref, x.ext, x.inp, Γ.g x.inp.nonce⟩ ∧
      Γ.v.ν.getD x.inp.nonce zero = Γ.f x.inp.nonce := by
  obtain ⟨r, a, b, c⟩ := g.recs
  exact ⟨r, a, c, by rw [V.hidden, if_pos h.2, b], ok.ν _ h.2⟩

theorem text_real {x : HCred} (g : Γ.Good x) :
    text x (Γ.f x.inp.nonce, Γ.g x.inp.nonce) = (x.map Γ.f Γ.g).header := by
  simp [text, Cred.map, Inp.map, g.auth]

theorem text_alike {refs} {x x' : HCred} (h : AlikeH refs x x') (o) : text x o = text x' o := by
  obtain ⟨a, b, c, d, -⟩ := h
  simp [text, Cred.map, Inp.map, a, b, c, d]
  rfl

theorem Mid.drop {wB : BWorld pd} {wH : HWorld pd} (h : Mid Γ (fun _ => True) wB wH) (j : ℕ) :
    Mid Γ (fun _ => True) { wB with headers := wB.headers.set j none }
      ({ wH.1 with headers := wH.1.headers.set j none }, wH.2) :=
  { h with hdr := ⟨by simp [h.hdr.1], fun i => by
      simp only [join_set]; split_ifs
      · simp
      · exact h.hdr.2 i⟩ }

theorem Mid.close {wB : BWorld pd} {wH : HWorld pd} (h : Mid Γ (fun _ => True) wB wH) {j i : ℕ}
    (hi : Γ.Holds (.hdr j) i) :
    Mid { Γ with v := Γ.v.close i } (fun _ => True) { wB with headers := wB.headers.set j none }
      ({ wH.1 with headers := wH.1.headers.set j none }, wH.2) := by
  obtain ⟨ok, k, hd⟩ := close_ok h.ok hi
  refine ⟨ok, h.refsH, h.refsB, h.walH, h.walB, by simp [h.cnt, V.close], h.loadsH, h.loadsB, h.startsH, h.startsB,
    ⟨by simp [h.hdr.1], fun j' => ?_⟩, h.objs.keep fun n _ => k n⟩
  simp only [join_set]; split_ifs with c
  · simp
  · exact ⟨(h.hdr.2 j').1, fun x hx => ⟨((k 0).good x ((h.hdr.2 j').2 x hx).1).1, hd j' c _ ((h.hdr.2 j').2 x hx).2⟩⟩

theorem obj_cases {wB : BWorld pd} {wH : HWorld pd} (h : Mid Γ (fun _ => True) wB wH) (n : ℕ) :
    (wB.objs[n]? = none ∧ wH.1.objs[n]? = none) ∨
      ∃ o, wH.1.objs[n]? = some o ∧ wB.objs[n]? = some (o.real Γ) ∧ ObjOk Γ n o := by
  cases e : wH.1.objs[n]? with
  | none => exact .inl ⟨by simpa [h.objs.1] using e, rfl⟩
  | some o => exact .inr ⟨o, rfl, (h.objs.2 n o trivial e).2, (h.objs.2 n o trivial e).1⟩

theorem query_rel (hU : 2 ^ 24 ≤ U) (k) (lim : Party Q R Leak ρ) (b) (q : MQ (lib pd)) (x y) (h : Rel x y) :
    PRel (fun o o' => o.1 = o'.1 ∧ Rel o.2 o'.2) (through (plain U k b) (gC lim) q x)
      (through (pub U k) (gV (M := M) S lim b) q y) := by
  obtain ⟨wB, cl⟩ := x
  obtain ⟨wH, v, _⟩ := y
  obtain ⟨rfl, Γ, rfl, h⟩ := h
  have same : Rel (wB, cl) (wH, Γ.v, cl) := ⟨rfl, Γ, rfl, h⟩
  cases q with
  | new cfg wal =>
    simp only [through, plain, pub]
    split_ifs with c
    · refine .pure ⟨rfl, rfl, Γ, rfl, { h with objs := ⟨by simp [h.objs.1], fun n o _ e => ?_⟩ }⟩
      rcases lt_or_ge n wH.1.objs.length with l | l
      · rw [List.getElem?_append_left l] at e
        rw [List.getElem?_append_left (h.objs.1 ▸ l)]
        exact h.objs.2 n o trivial e
      · rw [List.getElem?_append_right l] at e
        rw [List.getElem?_append_right (h.objs.1 ▸ l), h.objs.1]
        obtain ⟨e1, rfl⟩ : n - wH.1.objs.length = 0 ∧ _ = o := by simpa [List.getElem?_singleton] using e
        exact ⟨⟨c.1, fun e => absurd rfl e, rfl, rfl⟩, by rw [e1]; rfl⟩
    · exact .pure ⟨rfl, same⟩
  | start n op field origin now =>
    simp only [through, plain, pub]
    obtain ⟨e1, e2⟩ | ⟨o, e1, e2, ho⟩ := obj_cases h n <;> simp only [e1, e2]
    · exact .pure ⟨rfl, same⟩
    · obtain ⟨cfg, mem, pos, td, wal, key, opened⟩ := o
      have h1 : Γ.KeyInv mem key := by cases td; exacts [ho.2.1, ho.2.1.1]
      obtain ⟨a1, Γ', a2, a3⟩ := enter_rel (n := n) h.weaken (o := ⟨cfg, mem, pos, td, wal, key, []⟩)
        (oB := { Obj.real Γ ⟨cfg, mem, pos, td, wal, key, opened⟩ with opened := [] }) ho.1
        (loc_start ho.1 h1 op field origin now) ⟨rfl, rfl, rfl, rfl⟩
      rw [Ctx.real, map_start] at a1 a3
      exact .pure ⟨a1, rfl, Γ', a2, a3⟩
  | step n ev fault =>
    simp only [through, plain, pub]
    obtain ⟨e1, e2⟩ | ⟨o, e1, e2, ho⟩ := obj_cases h n <;> simp only [e1, e2]
    · exact .pure ⟨rfl, same⟩
    · obtain ⟨cfg, mem, pos, _ | a, wal, key, opened⟩ := o
      · exact .pure ⟨rfl, same⟩
      · simp only [Obj.real, Option.map_some, map_def, drive_bind, bind_assoc']
        refine .bind (perform_rel S hU h (o := ⟨cfg, mem, pos, some a, wal, key, opened⟩) ho.1 ho.2.1 ho.2.2 ev fault cl) ?_
        rintro ⟨⟨l, ev, wB', oB⟩, cl'⟩ ⟨⟨_, ev', wH', o⟩, _, _⟩ ⟨rfl, rfl, hc, e, Γ', rfl, h', a1, a2⟩
        obtain ⟨b1, Γ'', b2, b3⟩ := enter_rel h' hc a1 e
        dsimp only at a2 b1 b3
        rw [← a2] at b1 b3
        exact .pure ⟨congrArg _ b1, rfl, Γ'', b2, b3⟩
  | reveal j =>
    obtain ⟨e1, e2⟩ := h.hdr.2 j
    simp only [through, plain, pub, e1]
    cases e : wH.1.headers[j]?.join with
    | none => exact .pure ⟨rfl, rfl, Γ, rfl, h.drop j⟩
    | some x =>
      obtain ⟨g, hh⟩ := e2 x e
      obtain ⟨r, -, -, a1, a2⟩ := hidden_of h.ok g hh
      simp only [drive_map, drive_call, gV,  eager, a1, a2, auth, Bool.false_eq_true, if_false]
      exact .pure ⟨congrArg some (text_real g).symm, rfl, _, (by rfl), h.close hh⟩
  | pair j j' =>
    obtain ⟨e1, e2⟩ := h.hdr.2 j
    obtain ⟨e1', e2'⟩ := h.hdr.2 j'
    simp only [through, plain, pub, e1, e1']
    cases e : wH.1.headers[j]?.join with
    | none => exact .pure ⟨rfl, same⟩
    | some x =>
      cases e' : wH.1.headers[j']?.join with
      | none => exact .pure ⟨rfl, same⟩
      | some x' =>
        obtain ⟨g, hh⟩ := e2 x e
        obtain ⟨g', hh'⟩ := e2' x' e'
        simp only [Option.map_some]
        by_cases c : j ≠ j' ∧ AlikeH wH.1.refs x x'
        swap
        · rw [if_neg c, if_neg (by rwa [alike_iff h.ok g g', h.refsB, ← h.refsH])]
          exact .pure ⟨rfl, same⟩
        rw [if_pos c, if_pos (by rwa [alike_iff h.ok g g', h.refsB, ← h.refsH])]
        rw [h.refsH] at c
        obtain ⟨r, m, s, a1, a2⟩ := hidden_of h.ok g hh
        obtain ⟨r', m', s', a1', a2'⟩ := hidden_of h.ok g' hh'
        have ne : x.inp.nonce ≠ x'.inp.nonce := fun e => c.1 (Place.hdr.inj (hh.1.symm.trans (e ▸ hh'.1)))
        have sm : Rec.Same ⟨r, x.ext, x.inp, Γ.g x.inp.nonce⟩ ⟨r', x'.ext, x'.inp, Γ.g x'.inp.nonce⟩ :=
          ⟨c.2.2.2.2.2 r m r' m' s (s'.trans c.2.2.2.2.1.symm), c.2.1, c.2.2.1, c.2.2.2.1, c.2.2.2.2.1⟩
        have h2 := (h.close hh).close (j := j') (i := x'.inp.nonce) ((close_ok h.ok hh).2.2 j' (Ne.symm c.1) _ hh')
        have t1 := text_real g
        have t2 := (text_alike c.2 _).trans (text_real g')
        cases b <;> simp only [drive_map, drive_call, gV,  eager, a1, a1', a2, a2', auth, Bool.false_eq_true,
          if_false, if_pos (And.intro ne sm), if_true] <;>
          exact .pure ⟨by simp [t1, t2], rfl, _, (by rfl), h2⟩

theorem tie (hU : 2 ^ 24 ≤ U) (M : Model Q R) (pd) : Tie S U M pd := by
  intro k lim b A
  have e := (flat S M lim b (toVault U k A)).1
  rw [withClients, withClients, e, toVault, serve_map, serve_map, serve_wrap, serve_wrap]
  have : realParty S lim b = eager S (leftOf (S.clients lim)) id false ⊤ b := by
    rw [realParty]; congr 1
  simp only [run_map', PMF.map_comp, this]
  refine close_zero ((run_lift_of (Ψ := fun o o' => o.1 = o'.1) fun t => (drive_lift Rel
    (fun q s s' t h => (query_rel S hU k (S.clients lim) b q s s' h t).mono (fun _ _ e => ⟨e.1.1, e.1.2, e.2⟩) le_rfl) A
    ?_ t).mono (fun _ _ e => e.1) le_rfl).close fun _ _ e => e)
  refine ⟨rfl, ⟨{}, [], fun _ => ⟨0, []⟩, fun _ => [], fun _ => [], fun _ => .obj 0⟩, rfl,
    ⟨rfl, by simp, by simp, fun _ _ => rfl, fun _ => ⟨⟨by simp, by simp, by simp, by simp⟩, by simp, by simp⟩⟩,
    rfl, rfl, rfl, fun _ => rfl, rfl, rfl, rfl, rfl, rfl, ⟨rfl, by simp⟩, rfl, by simp⟩

end Sylvanite.Tok.Pub
