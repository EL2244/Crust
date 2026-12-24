import Gyre.Async.Proof.Digests.Inst
import Gyre.Async.Proof.Digests.NamedSend
import Gyre.Async.Quantum.Proof.Hashed.LiftPlan
import Gyre.Async.Quantum.Proof.Hashed.LiftPull
open Gyre.Async.Digests Common
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Hashed.Lifts
open Gyre.Async.Arith Gyre.Async Gyre.Async.Ctx Gyre.Async.Basic Gyre.Async.Base Gyre.Async.Game Gyre.Async.Rename Classical
variable {L : Type} [Field L] [Algebra Fq L] (S : Scene L) (σ : State ℕ (V L)) (x : Proc ℕ (V L))
def Dealt (lf : Leaf ℕ (V L)) : Prop := ∃ x ∈ σ.procs, ∃ Hd key item, .made lf.sid lf.l (.deal Hd key item) ∈ x.mem ∧
  lf ∈ S.c.mkRoot lf.sid (Mv.position x.party lf.sid) Hd.prev Hd.N lf.l key item
def Placed (lf : Leaf ℕ (V L)) : Prop := Hidden S.p lf → Dealt S σ lf ∧ lf.h ≠ 0
def PayOk (s : Sd L) (l : ℕ) : Pay ℕ (V L) → Prop
  | .deal H key item => let i := Mv.position x.party s
      key = keyOf (keys S.τ s H.b i) l ∧ item.length = (S.c.itemVals s i H.prev H.N l).length ∧ l ∈ s.members ∧
        rootOf H l = rootOn S.dig s H.b i l (S.c.mkRoot s i H.prev H.N l key item) ∧ (∃ sh, .joined s i sh ∈ x.mem) ∧
          .dealt s (keys S.τ s H.b i) H ∈ x.mem
  | .answer _ _ lvs => ∀ lf ∈ lvs, Placed S σ lf
  | .forward _ _ lf => Placed S σ lf
  | .complaint i b _ | .help i b _ _ => ∃ q, .failed s b i q ∈ x.mem
  | .mulVec st xs salt => salt = S.ς (s, st, Mv.position x.party s, l) ∧ ∃ pf, .proved s st 2 (Mv.position x.party s) pf ∈ x.mem ∧
      pf.hashes[l - 1]? = some ([], S.dig.vec s st (Mv.position x.party s) l (xs, salt))
  | _ => True
def FactOk : Fact ℕ (V L) → Prop
  | .made s l pay => PayOk S σ x s l pay
  | .got s j pay => (j = Mv.position x.party s → PayOk S σ x s j pay ∧ payKind pay ≠ 1) ∧
      ∀ st pf, pay = .proof st pf → S.c.honest s j = true ∨ ∀ e ∈ pf.hashes, e.1 = []
  | .dealt s ks H => .first s (Mv.position x.party s) H ∈ x.mem ∧ ∃ sh, .joined s (Mv.position x.party s) sh ∈ x.mem ∧ ∀ l ∈ s.members, l ≠ Mv.position x.party s →
      .made s l (.deal H (keyOf ks l) (S.c.mkItem s (Mv.position x.party s) H.prev H.N ks sh l)) ∈ x.mem
  | .proved s st run j pf => (∃ sh, .joined s j sh ∈ x.mem) ∧ (run = 1 ∧ pf.dg.isSome ∧ pf.hashes = [] ∨ run = 2 ∧
      ∃ v : ℕ → List (V L), pf.hashes = s.positions.map fun k => ([], S.dig.vec s st j k (v k, S.ς (s, st, j, k))))
  | _ => True
structure Inv : Prop where
  facts : ∀ x ∈ σ.procs, ∀ y ∈ x.mem, FactOk S σ x y
  uniq : ∀ s st run j pf pf', σ.Had (.proved s st run j pf) → σ.Had (.proved s st run j pf') → pf = pf'
  cap : S.p.Capped σ
def Drawn : Act ℕ (V L) → Prop
  | .loc pid (.deal (.deal s b ks _)) => ∀ x, σ.running pid = some x → ks = keys S.τ s b (positionOf x s)
  | .loc pid (.arith (.mulSend s st salts)) => ∀ x, σ.running pid = some x → salts = s.positions.map fun k => S.ς (s, st, positionOf x s, k)
  | .inject _ _ (.frame fr) => ∀ st pf, fr.pay = .proof st pf → ∀ e ∈ pf.hashes, e.1 = []
  | _ => True
variable {S σ x} {σ' : State ℕ (V L)} {x' : Proc ℕ (V L)}
theorem drawn {a b} (h : named S.p S.τ S.ς σ a = some b) : Drawn S σ b := by
  rcases a with _ | _ | ⟨pid, y⟩ | ⟨pid, a⟩ | _ | ⟨pid, q, y⟩ | _
  · cases h; trivial
  · cases h; trivial
  · cases y <;> simp only [named, Setup.resolve, Option.ite_none_right_eq_some, Option.some.injEq] at h <;>
      first | (obtain ⟨-, rfl⟩ := h; trivial) | (subst h; trivial)
  · rcases a with a | a | _ | _ | _ | _ | _ | ⟨s, l, y⟩
    · cases a
      case deal =>
        obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 h
        exact fun x' e => by rw [hx] at e; cases e; rfl
      all_goals cases h; trivial
    · cases a
      case mulSend =>
        obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 h
        exact fun x' e => by rw [hx] at e; cases e; rfl
      all_goals cases h; trivial
    iterate 5 cases h; trivial
    · simp only [named, named_send, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨_, -, _, -, rfl⟩ := h
      trivial
  · cases h; trivial
  · rcases y with fr | _ | _
    · cases h
      intro st pf e
      obtain ⟨s, _, _, _, _, y⟩ := fr
      cases y <;> simp only [shaped, reduceCtorEq, Pay.proof.injEq] at e
      obtain ⟨-, rfl⟩ := e
      exact List.forall_mem_map.2 fun _ _ => rfl
    all_goals cases h; trivial
  · cases h; trivial
theorem Dealt.mono (h : ∀ x ∈ σ.procs, ∃ x' ∈ σ'.procs, x'.party = x.party ∧ ∀ y ∈ x.mem, y ∈ x'.mem) {lf} :
    Dealt S σ lf → Dealt S σ' lf := fun ⟨x, hx, H, key, item, h1, h2⟩ =>
  let ⟨x', hx', e, hm⟩ := h x hx
  ⟨x', hx', H, key, item, hm _ h1, e ▸ h2⟩
theorem PayOk.mono (h : ∀ x ∈ σ.procs, ∃ x' ∈ σ'.procs, x'.party = x.party ∧ ∀ y ∈ x.mem, y ∈ x'.mem) (e : x'.party = x.party)
    (hm : ∀ y ∈ x.mem, y ∈ x'.mem) {s l pay} (k : PayOk S σ x s l pay) : PayOk S σ' x' s l pay := by
  cases pay <;> simp only [PayOk, e] at k ⊢
  · exact ⟨k.1, k.2.1, k.2.2.1, k.2.2.2.1, k.2.2.2.2.1.imp fun _ => hm _, hm _ k.2.2.2.2.2⟩
  · exact fun lf h1 h2 => (k lf h1 h2).imp_left (·.mono h)
  · exact fun h2 => (k h2).imp_left (·.mono h)
  · exact k.imp fun _ => hm _
  · exact k.imp fun _ => hm _
  · exact ⟨k.1, k.2.imp fun _ e => ⟨hm _ e.1, e.2⟩⟩
theorem FactOk.mono (h : ∀ x ∈ σ.procs, ∃ x' ∈ σ'.procs, x'.party = x.party ∧ ∀ y ∈ x.mem, y ∈ x'.mem) (e : x'.party = x.party)
    (hm : ∀ y ∈ x.mem, y ∈ x'.mem) {y} (k : FactOk S σ x y) : FactOk S σ' x' y := by
  cases y <;> try trivial
  · exact PayOk.mono h e hm k
  · exact ⟨fun j => ((k.1 (e ▸ j)).imp_left (PayOk.mono h e hm)), k.2⟩
  · obtain ⟨k0, sh, k1, k2⟩ := k
    exact ⟨e ▸ hm _ k0, sh, e ▸ hm _ k1, fun l h1 h2 => e ▸ hm _ (k2 l h1 (e ▸ h2))⟩
  · exact ⟨k.1.imp fun _ => hm _, k.2⟩
theorem pair_iff {s : Sd L} {i l} : S.p.pair s i l ↔ S.c.honest s i = true ∧ S.c.honest s l = true := Digests.pair_iff rfl
variable (I : Inv S σ) (U : Pull S.c σ) (hx : x ∈ σ.procs)
include I U hx
theorem got_ok {s h pay} {y : ℕ × Share (V L)} (hg : .got s h pay ∈ x.mem) (hp : pay ≠ .hello) (hh : S.c.honest s h = true) (hy : .joined s y.1 y.2 ∈ x.mem) :
    ∃ w ∈ σ.procs, Mv.position w.party s = h ∧ PayOk S σ w s y.1 pay ∧ (payKind pay = 1 → .made s y.1 pay ∈ w.mem) := by
  obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 hx
  rcases U.source x hx s h pay hg hp hh with ⟨sh, h1⟩ | ⟨w, hw, ⟨sh, h1⟩, l, sh', h2, h3⟩
  · obtain ⟨-, rfl, -⟩ := U.one n n x x hn hn s _ _ _ _ h1 hy (.inr rfl)
    have e := (U.position x hx _ _ _ h1).1
    exact ⟨x, hx, e, ((I.facts x hx _ hg).1 e.symm).1, fun k => absurd k ((I.facts x hx _ hg).1 e.symm).2⟩
  · obtain ⟨-, rfl, -⟩ := U.one n n x x hn hn s _ _ _ _ h2 hy (.inr rfl)
    exact ⟨w, hw, (U.position w hw _ _ _ h1).1, I.facts w hw _ h3, fun _ => h3⟩
theorem blamed {s l i b pay} (hg : .got s l pay ∈ x.mem) (hp : (∃ zs, pay = .complaint i b zs) ∨ ∃ k lf, pay = .help i b k lf) :
    ¬ S.p.pair s i l := fun h => by
  obtain ⟨h1, h2⟩ := pair_iff.1 h
  obtain ⟨-, j, sh, hy⟩ := U.sender x hx _ _ _ hg
  obtain ⟨w, hw, -, k, -⟩ := got_ok I U hx (y := (j, sh)) hg (by rintro rfl; simp at hp) h2 hy
  obtain ⟨q, hq⟩ : ∃ q, .failed s b i q ∈ w.mem := by obtain ⟨_, rfl⟩ | ⟨_, _, rfl⟩ := hp <;> exact k
  simp [U.failed w hw _ _ _ _ hq] at h1
omit I U hx in
theorem help_name {s h b i i' b' k lf} (hp : x.frame s h (6, none, b, i) = some (.help i' b' k lf)) :
    .got s h (.help i b k lf) ∈ x.mem := by
  obtain ⟨h1, h2⟩ := Opening.frame_mem hp
  simp only [Pay.name, Prod.mk.injEq, true_and] at h2
  obtain ⟨rfl, rfl⟩ := h2
  exact h1
omit I U hx in
theorem stubs_got {b s i H l z} (h : (s, i, H, l, z) ∈ stubs x b) : ∃ n zs, .got s l (.complaint i n zs) ∈ x.mem := by
  unfold stubs at h
  split at h
  swap
  · cases h
  rename_i s' b' i' l'
  cases e2 : countedHere .none x s' b' i' with
  | none => simp [e2] at h
  | some H' =>
  cases e3 : complaintOf .none x s' b' i' H' l' with
  | none => simp [e2, e3] at h
  | some zs =>
  simp only [e2, e3, Option.bind_some, Option.map_some, Option.getD_some, List.mem_map, Prod.mk.injEq] at h
  obtain ⟨-, -, rfl, rfl, -, rfl, -⟩ := h
  simp only [complaintOf, Option.bind_eq_some_iff] at e3
  obtain ⟨_, -, pay, hp, e⟩ := e3
  split at e
  · obtain ⟨h1, h2⟩ := Opening.frame_mem hp
    simp only [Pay.name, Prod.mk.injEq, true_and] at h2
    obtain ⟨rfl, rfl⟩ := h2
    exact ⟨_, _, h1⟩
  · cases e
theorem tested_dealt {b s i H l lf} (h : (s, i, H, l, lf) ∈ tested S.c x b) (hn : lf.sid = s ∧ lf.i = i ∧ lf.l = l) :
    Placed S σ lf := fun hid => by
  obtain ⟨h0, h2⟩ := id hid
  rw [hn.1, hn.2.1, hn.2.2] at h0
  have h1 := pair_iff.1 h0
  rw [hn.1, pair_iff] at h2
  unfold tested at h
  split at h
  · simp only [Option.mem_toList, Option.bind_eq_some_iff] at h
    obtain ⟨H', -, pay, hp, h⟩ := h
    split at h
    · obtain ⟨lf', h3, e⟩ := Option.map_eq_some_iff.1 h
      cases e
      have hg := (Opening.frame_mem hp).1
      obtain ⟨-, j, sh, hy⟩ := U.sender x hx _ _ _ hg
      obtain ⟨w, -, -, k, -⟩ := got_ok I U hx (y := (j, sh)) hg nofun h1.1 hy
      exact k lf (List.mem_of_find?_eq_some h3) hid
    · cases h
  · rename_i s' b' i' hs
    cases e1 : S.c.live x s' <;> cases e2 : countedHere .none x s' b' i' <;>
      simp only [e1, e2, Option.bind_none, Option.bind_some, Option.map_none, Option.map_some, Option.getD_none, Option.getD_some,
        List.not_mem_nil, List.mem_map, Prod.mk.injEq] at h
    obtain ⟨lf', h3, rfl, rfl, rfl, rfl, rfl⟩ := h
    obtain ⟨j, -, h4⟩ := List.mem_filterMap.1 (List.mem_of_mem_take h3)
    obtain ⟨pay, hp, h5⟩ := Option.bind_eq_some_iff.1 h4
    split at h5
    · simp only [Option.ite_none_right_eq_some, Option.some.injEq] at h5
      obtain ⟨rfl, rfl⟩ := h5
      have hg := (Opening.frame_mem hp).1
      obtain ⟨w, -, -, k, -⟩ := got_ok I U hx hg nofun (h2.resolve_left (U.sender x hx _ _ _ hg).1).1 (live_some e1).2
      exact k hid
    · cases h5
  · rename_i s' b' i' l' hs
    cases e2 : countedHere .none x s' b' i' <;> simp only [e2, Option.map_none, Option.map_some, Option.getD_none,
      Option.getD_some, List.not_mem_nil, List.mem_filterMap, Option.bind_eq_some_iff] at h
    obtain ⟨_, -, pay, hp, h⟩ := h
    split at h <;> cases h
    exact absurd h0 (blamed I U hx (help_name hp) (.inr ⟨_, _, rfl⟩))
  · cases h
end Gyre.Async.Hashed.Lifts
