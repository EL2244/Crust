import Refine.GyreHelpedBatch.Statement.KeyShares
import Refine.GyreHelpedBatch.Proof.KeyJoinAgree
/-! # What the digest of a run covers between the batches -/
noncomputable section
namespace Refine.GyreHelpedBatch.KeyJoin
open Rust Classical Finset Common Polynomial Refine.GyreHelped _root_.GyreHelped.Engine
open List (ofFn)
open gyre_helped.wire (Abort)
set_option maxRecDepth 100000

theorem three_apart : ∀ {x y : List Fq} {a b : Bytes}, x.length = y.length → three x ++ a = three y ++ b → x = y ∧ a = b
  | [], [], _, _, _, h => ⟨rfl, h⟩
  | u :: x, v :: y, a, b, l, h => by
    simp only [three, List.flatMap_cons, List.append_assoc] at h
    obtain ⟨e1, e2⟩ := List.append_inj h (by simp)
    obtain ⟨e3, e4⟩ := three_apart (Nat.succ.inj l) e2
    exact ⟨by rw [ZMod.val_injective _ (le_inj (u.val_lt.trans (by decide)) (v.val_lt.trans (by decide)) e1), e3], e4⟩
theorem lists_apart {n : ℕ} : ∀ {x y : List (List Fq)}, x.length = y.length → (∀ v ∈ x, v.length = n) → (∀ v ∈ y, v.length = n) →
    x.flatMap three = y.flatMap three → x = y
  | [], [], _, _, _, _ => rfl
  | u :: x, v :: y, l, hx, hy, h => by
    obtain ⟨e1, e2⟩ := three_apart ((hx u (by simp)).trans (hy v (by simp)).symm) h
    rw [e1, lists_apart (Nat.succ.inj l) (fun z m => hx z (by simp [m])) (fun z m => hy z (by simp [m])) e2]

/-- The next digest of a run. -/
def nextKey (O : Oracles) (d b : Bytes) : Bytes := ofFn (O.digest (label "keygen-common") [d, b])
/-- The views between the batches with their digests, from the name r of the run and the digest d of batch 1. -/
inductive Chain (O : Oracles) (M : ℕ) (S : List Bytes → Prop) (T : Ext Fq → (Fin M → List Fq) → Prop) (r d : Bytes) : ℕ → List (Input 1) → Bytes → Prop
  | start : S [r, d] → Chain O M S T r d 0 [] (nextKey O r d)
  | coins {V g b L} : Chain O M S T r d 0 V g → S [g, b] → readLists M 16 b = some L → Chain O M S T r d 1 (V ++ [.listed (polysOf M 16 L)] ++
      [.coin fun c => O.values (label "form-coin") [nextKey O g b, three ((polysOf M 16 L).map (·.eval 0))] c]) (nextKey O g b)
  | echoed {V g} : Chain O M S T r d 1 V g → S [g, []] → Chain O M S T r d 2 (V ++ [.echoed]) (nextKey O g [])
  | form {V g b L} : Chain O M S T r d 2 V g → S [g, b] → readLists M 32 b = some L → (∀ ps δ, V = [.listed ps, .coin δ, .echoed] → T δ L) →
      Chain O M S T r d 3 (V ++ [.listed (polysOf M 32 L)]) (nextKey O g b)
  | rho {V g} {L : Fin M → List Fq} : Chain O M S T r d 3 V g → S [g, (ofFn L).flatMap three] → (∀ a, (L a).length = 32) →
      Chain O M S T r d 4 (V ++ [.sealed (polysOf M 32 L)]) (nextKey O g ((ofFn L).flatMap three))
variable {O : Oracles} {K : Kem} {raw : Bytes → List Bytes → ℕ → Fin 256} {S : List Bytes → Prop}
theorem Chain.unique {M T T' r d r' d' n V g} (inj : ∀ x x', S x → S x' → O.digest (label "keygen-common") x = O.digest (label "keygen-common") x' → x = x')
    (h : Chain O M S T r d n V g) : ∀ {V' g'}, Chain O M S T' r' d' n V' g' → g = g' → r = r' ∧ d = d' ∧ V = V' := by
  have back {a b a' b'} (s : S [a, b]) (s' : S [a', b']) (e : nextKey O a b = nextKey O a' b') : a = a' ∧ b = b' := by
    simpa using inj _ _ s s' (List.ofFn_injective e)
  induction h with
  | start s => intro _ _ h' e; cases h' with | start s' => exact ⟨(back s s' e).1, (back s s' e).2, rfl⟩
  | coins _ s rd ih =>
    intro _ _ h' e
    cases h' with | coins c s' rd' =>
    obtain ⟨rfl, rfl⟩ := back s s' e
    obtain ⟨a, b, rfl⟩ := ih c rfl
    cases rd.symm.trans rd'
    exact ⟨a, b, rfl⟩
  | echoed _ s ih =>
    intro _ _ h' e
    cases h' with | echoed c s' =>
    obtain ⟨a, b, rfl⟩ := ih c (back s s' e).1
    exact ⟨a, b, rfl⟩
  | form _ s rd _ ih =>
    intro _ _ h' e
    cases h' with | form c s' rd' =>
    obtain ⟨rfl, rfl⟩ := back s s' e
    obtain ⟨a, b, rfl⟩ := ih c rfl
    cases rd.symm.trans rd'
    exact ⟨a, b, rfl⟩
  | rho _ s ln ih =>
    intro _ _ h' e
    cases h' with | rho c s' ln' =>
    obtain ⟨a, b, rfl⟩ := ih c (back s s' e).1
    rw [List.ofFn_injective (lists_apart (by simp) (List.forall_mem_ofFn_iff.2 ln) (List.forall_mem_ofFn_iff.2 ln') (back s s' e).2)]
    exact ⟨a, b, rfl⟩

variable {w : Member} {j : Fin w.c.M} {y : Party w.c}
/-- The node of the plan after each view of a chain. -/
def Shape (w : Member) (j : Fin w.c.M) (o : Key.Out1 Fq) (F : Key.Forms Fq w.c.N w.c.M 284 11) (N : Tail w) : ℕ → Prop
  | 0 => N = tailC w j o F 0
  | 1 => ∃ δ, N = .echo (tailF w j o F 0 δ)
  | 2 => ∃ δ, N = tailF w j o F 0 δ
  | 3 => N = tailR w j o F 0 ∨ N = .stop
  | 4 => (∃ ρ, N = tailT w j o F 0 ρ) ∨ N = .stop
  | _ => False
theorem Chain.shape {T r d n V g} (o F) (h : Chain O w.c.M S T r d n V g) :
    Shape w j o F ((tailC w j o F 0).run V) n ∧ V.countP (· matches .sealed _) = if n = 4 then 1 else 0 := by
  induction h with
  | start => exact ⟨rfl, rfl⟩
  | coins _ _ _ ih =>
    rw [Plan.run_concat, Plan.run_concat, show Plan.run _ _ = _ from ih.1, List.countP_append, List.countP_append, ih.2, tailC,
      Plan.after_list_listed, if_pos (by rw [polys_length]; simp)]
    exact ⟨⟨_, rfl⟩, rfl⟩
  | echoed _ _ ih =>
    obtain ⟨⟨δ, e⟩, c⟩ := ih
    rw [Plan.run_concat, e, List.countP_append, c]
    exact ⟨⟨δ, rfl⟩, rfl⟩
  | form _ _ _ _ ih =>
    obtain ⟨⟨δ, e⟩, c⟩ := ih
    rw [Plan.run_concat, e, List.countP_append, c, tailF, Plan.after_list_listed, if_pos (by rw [polys_length]; simp)]
    exact ⟨by split_ifs; exacts [.inl rfl, .inr rfl], rfl⟩
  | rho _ _ _ ih =>
    obtain ⟨e | e, c⟩ := ih <;> rw [Plan.run_concat, e, List.countP_append, c]
    · rw [tailR, Plan.after_sealed_sealed, if_pos (by rw [polys_length]; simp)]
      exact ⟨by split_ifs; exacts [.inl ⟨_, rfl⟩, .inr rfl], rfl⟩
    · exact ⟨.inr rfl, rfl⟩
theorem shape_of (hg : Good O w j y) (hp : y.phase = .middle) {T r d n} (h : Chain O w.c.M S T r d n y.view y.dg) :
    ∃ o, Shape w j o (y.forms O w j) (y.node O w j) n ∧ y.seals w = if n = 4 then 1 else 0 := by
  unfold Good at hg
  rw [hp] at hg
  obtain ⟨-, o, ho, -⟩ := hg
  exact ⟨o, by rw [Party.node, rest_some O w j y ho]; exact h.shape o _⟩
theorem hear_echo_eq {b y₁ k} (n : y.node O w j = .echo k) (e : y.hear O w j b = .ok y₁) : y₁ = (y.absorb O w []).after w [.echoed] := by
  unfold Party.hear Party.unsealed at e
  rw [n] at e
  dsimp only at e
  split at e
  · rename_i L τ rd
    obtain ⟨z, -, ez⟩ := Option.map_eq_some_iff.1 rd
    have nil (a) : L a = [] := List.eq_nil_of_length_eq_zero ((congrArg (fun u => (u.1 a).length) ez).symm.trans (z.2 a).1)
    rw [show (ofFn L).flatMap three = [] from List.flatMap_eq_nil_iff.2 (List.forall_mem_ofFn_iff.2 fun a => by rw [nil a]; rfl)] at e
    split_ifs at e <;> cases e
    rfl
  · cases e
theorem node_absorb (y : Party w.c) (b i) : ((y.absorb O w b).after w [i]).node O w j = (y.node O w j).after i := node_step rfl rfl
/-- The list of the test of form, and what a helper tests of the lists that reach it. -/
def formList (w : Member) (F : Key.Forms Fq w.c.N w.c.M 284 11) (δ : Ext Fq) : List (Fq × ℕ) :=
  (ofFn (F.shareComb δ)).map (·, w.c.h) ++ [w.c.l].flatMap fun l => (ofFn (F.levelComb l δ)).map (·, l + w.c.h - 1)
def TookForm (w : Member) (j : Fin w.c.M) (F : Key.Forms Fq w.c.N w.c.M 284 11) (δ : Ext Fq) (L : Fin w.c.M → List Fq) : Prop :=
  L j = (formList w F δ).map (·.1) ∧ Party.Fit w (formList w F δ) L
theorem run_three (o F ps δ) : (tailC w j o F 0).run [.listed ps, .coin δ, .echoed] = if ps.length = 16 then tailF w j o F 0 δ else .stop := by
  rw [tailC, Plan.run_cons, Plan.after_list_listed, List.length_map, List.length_ofFn]
  split_ifs <;> rfl
/-- One answered message between the batches extends the chain. -/
theorem Chain.step {r d n b y₁} (hg : Good O w j y) (hp : y.phase = .middle) (h : Chain O w.c.M S (TookForm w j (y.forms O w j)) r d n y.view y.dg)
    (s : S [y.dg, y.taken O w j b])
    (e : y.hear O w j b = .ok y₁) {z} (sp : (y₁.toss O w j).speak O w j = .ok z) (hz : z.2 = y₁.toss O w j) :
    ∃ n', Chain O w.c.M S (TookForm w j (y.forms O w j)) r d n' z.2.view z.2.dg := by
  obtain ⟨o, sh, sl⟩ := shape_of hg hp h
  rw [Party.taken, if_neg (by simp [hp])] at s
  rw [hz]
  have still (c : ∀ t k, y₁.node O w j ≠ .coin t k) : y₁.toss O w j = y₁ := toss_same c
  match n, sh with
  | 0, sh =>
    rcases hears e with ⟨v, k, L, nd, rd, -, -, rfl⟩ | ⟨_, _, nd, -⟩ | ⟨_, _, _, _, nd, -⟩ <;> have q := nd.symm.trans sh <;> cases q
    rw [nd] at s
    rw [List.length_map, List.length_ofFn] at rd ⊢
    unfold Party.toss
    rw [node_absorb, nd, Plan.after_list_listed, if_pos (by rw [polys_length]; simp),
      show ((y.absorb O w b).after w [.listed (polysOf w.c.M 16 L)]).view = y.view ++ [_] from rfl, List.getLast?_concat]
    exact ⟨1, h.coins s rd⟩
  | 1, ⟨δ, sh⟩ =>
    obtain rfl := hear_echo_eq sh e
    rw [sh] at s
    rw [still fun t k q => by rw [node_absorb, sh] at q; cases q]
    exact ⟨2, h.echoed s⟩
  | 2, ⟨δ, sh⟩ =>
    rcases hears e with ⟨v, k, L, nd, rd, own, fit, rfl⟩ | ⟨_, _, nd, -⟩ | ⟨_, _, _, _, nd, -⟩ <;> have q := nd.symm.trans sh
    rotate_left
    · cases q
    · cases q
    have vl : v.length = 32 := by rw [(Plan.list.inj q).1]; simp
    rw [nd] at s
    rw [still fun t k' q' => by
      rw [node_absorb, nd, Plan.after_list_listed, if_pos (polys_length ..), (Plan.list.inj q).2] at q'
      beta_reduce at q'
      split_ifs at q' <;> cases q']
    rw [vl] at rd ⊢
    refine ⟨3, h.form s rd fun ps δ' hv => ?_⟩
    unfold Good at hg
    rw [hp] at hg
    obtain ⟨-, o', ho, -⟩ := hg
    rw [Party.node, rest_some O w j y ho, hv, run_three] at nd
    split_ifs at nd
    obtain rfl := (Plan.list.inj nd).1
    exact ⟨own, fit⟩
  | 3, sh =>
    rcases hears e with ⟨_, _, _, nd, -⟩ | ⟨_, _, nd, -⟩ | ⟨v, k, L, τ, nd, rd, -, -, rfl⟩ <;> rcases sh with sh | sh <;> have q := nd.symm.trans sh <;>
      first | cases q; done | skip
    have vl : v.length = 32 := by rw [(Plan.sealed.inj q).1]; simp
    rw [nd] at s
    simp only [rd, Option.map_some, Option.getD_some] at s
    rw [still fun t k' q' => by
      rw [sealedAs_node, nd, Plan.after_sealed_sealed, if_pos (polys_length ..), (Plan.sealed.inj q).2] at q'
      beta_reduce at q'
      split_ifs at q' <;> cases q']
    obtain ⟨x, -, ex⟩ := Option.map_eq_some_iff.1 rd
    unfold sealedAs
    dsimp only
    rw [if_pos (show y.seals w = 0 from sl), vl]
    exact ⟨4, h.rho s fun a => ((congrArg (fun u => (u.1 a).length) ex).symm.trans (x.2 a).1).trans vl⟩
  | 4, sh =>
    exfalso
    rcases hears e with ⟨_, _, _, nd, -⟩ | ⟨_, _, nd, -⟩ | ⟨v, k, L, τ, nd, rd, -, -, rfl⟩ <;> rcases sh with ⟨ρ, sh⟩ | sh <;>
      have q := nd.symm.trans sh <;> first | cases q; done | skip
    have nx : ∀ N, (sealedAs O w y v.length L).node O w j = N → N = .stop ∨ ∃ a c k, N = .deal a c k := fun N q' => by
      rw [sealedAs_node, nd, Plan.after_sealed_sealed, if_pos (polys_length ..), (Plan.sealed.inj q).2] at q'
      beta_reduce at q'
      subst q'
      unfold tailB batch
      split_ifs
      exacts [.inl rfl, .inr ⟨_, _, _, rfl⟩]
    rw [still fun t k' q' => by rcases nx _ q' with c | ⟨_, _, _, c⟩ <;> cases c] at sp hz
    obtain ⟨r', y'⟩ := z
    rcases speaks sp with ⟨_, _, q', -⟩ | ⟨_, q', -⟩ | ⟨_, _, q', -⟩ | ⟨_, _, _, -, q'⟩
    iterate 3 rcases nx _ q' with c | ⟨_, _, _, c⟩ <;> cases c
    have := congrArg Party.phase (q'.symm.trans hz)
    rw [(hear_still e).1, hp] at this
    cases this

theorem forms_eq {y' : Party w.c} (h : y'.runKey = y.runKey) (h' : y'.got = y.got) : y'.forms O w j = y.forms O w j := by
  unfold Party.forms Party.stream; rw [h, h']
variable {c : Committee} {u : Crew c} {Ch : Finset (Fin c.M)} {l : Fin c.M → List Bytes}
theorem chained {a : Fin c.M} (ha : a ∉ Ch) (m) (hm : m <+: l a) : let y := u.after O K raw a m
    (Early (w := u.member a) y ∨ y.phase = .circuit → y.dg = (u.member a).run O) ∧
    (y.phase = .middle → ∃ n, Chain O c.M (Extends O K raw u Ch l) (TookForm (u.member a) a (y.forms O (u.member a) a)) ((u.member a).run O) y.one.dg n y.view y.dg) := by
  induction m using List.reverseRecOn with
  | nil => exact ⟨fun _ => rfl, fun p => by cases p⟩
  | append_singleton m b ih =>
    have ih := ih ((List.prefix_append _ _).trans hm)
    have gd := good (O := O) (K := K) (raw := raw) (u := u) a m
    have s (h) : Extends O K raw u Ch l [_, _] := ⟨a, ha, m, b, hm, h, rfl⟩
    have t := turn (O := O) (w := u.member a) (j := a) rfl K (u.after O K raw a m) b
    dsimp only [Crew.after] at ih gd s t ⊢
    rw [after_snoc']
    generalize (u.member a).after O K raw m = y at *
    generalize y.round O K (u.member a) b = z at *
    cases t with
    | same e hp => exact ih
    | fails e => exact ⟨fun h => absurd h (by simp [Early]), fun h => absurd h (by simp [Early])⟩
    | early r ph lk la rk hp hq => exact ⟨fun _ => ih.1 (.inl (hp.imp_right (·.imp_right .inl))), fun h => by rcases hq with rfl | rfl | rfl <;> cases h⟩
    | deals r g hp => exact ⟨fun _ => ih.1 (.inl (.inr (.inr (.inr hp)))), fun h => by cases h⟩
    | one r hp => exact ⟨fun _ => ih.1 (.inr hp), fun h => by cases hp.symm.trans h⟩
    | two r hp => exact ⟨fun h => absurd h (by simp [Early, hp]), fun h => absurd h (by simp [Early, hp])⟩
    | finish hp => exact ⟨fun h => (by rcases h with (h | h | h | h) | h <;> cases h), fun h => by cases h⟩
    | ends hp => exact ⟨fun h => absurd h (by simp [Early]), fun h => absurd h (by simp [Early])⟩
    | drawn r r₁ y' hp _ ps sp =>
      replace s := s (.inr ⟨hp, ps⟩)
      rcases spoken sp with rfl | rfl
      · refine ⟨fun h => (by rcases h with (h | h | h | h) | h <;> cases h), fun _ => ⟨0, ?_⟩⟩
        rw [Party.taken, if_pos hp, ih.1 (.inr hp)] at s
        have := Chain.start (O := O) (M := c.M) (T := TookForm (u.member a) a (y.forms O (u.member a) a)) s
        rw [← view_nil gd hp, nextKey, ← ih.1 (.inr hp)] at this
        rw [← ih.1 (.inr hp)]
        exact this
      · exact ⟨fun h => (by rcases h with (h | h | h | h) | h <;> cases h), fun h => by cases h⟩
    | middle r y₁ y' hp e sp =>
      have s1 := hear_still e
      have s2 := (toss_still (O := O) (j := a) y₁).1
      rcases spoken sp with rfl | rfl
      · obtain ⟨n, h⟩ := ih.2 hp
        refine ⟨fun h => absurd h (by simp [Early, s2.1, s1.1, hp]), fun _ => ?_⟩
        rw [show Party.one _ = y.one from s2.2.trans s1.2, forms_eq (s2.4.trans s1.4) (s2.5.trans s1.5)]
        exact h.step gd hp (s (.inl hp)) e sp rfl
      · exact ⟨fun h => (by rcases h with (h | h | h | h) | h <;> cases h), fun h => by cases h⟩
theorem waits_at (hg : Good O w j y) {s T r d n} (hw : y.Waits O w j s) (h : Chain O w.c.M S T r d n y.view y.dg) :
    n = if s = 4 then 1 else s + 3 := by
  obtain ⟨o, sh, sl⟩ := shape_of hg hw.1 h
  have hs := hw.2
  match n, sh with
  | 0, sh => rw [show y.node O w j = _ from sh] at hs; exact hs.elim
  | 1, ⟨_, sh⟩ => rw [sh] at hs; rw [if_pos hs]
  | 2, ⟨_, sh⟩ => rw [sh] at hs; exact hs.elim
  | 3, .inl sh => rw [sh] at hs; rw [hs.trans sl]; rfl
  | 4, .inl ⟨_, sh⟩ => rw [sh] at hs; rw [hs.trans sl]; rfl
  | 3, .inr sh | 4, .inr sh => rw [sh] at hs; exact hs.elim

/-! ## Batch 1 -/
section First
variable {g : Geometry} {α T β : Type} {P : Plan g.κ T β} {f : Fq → T} {fα : α → β} {H : Bytes × List Bytes → Prop} {p p' : Part g α}
/-- The digest of a batch, from its name. -/
inductive From (O : Oracles) (H : Bytes × List Bytes → Prop) : Bytes → Bytes → Prop
  | start {x} : H (label "batch", x) → From O H (ofFn (O.digest (label "batch") x)) (ofFn (O.digest (label "batch") x))
  | next {r d b} : From O H r d → H (label "common", [d, b]) → From O H r (nextDg O d b)
theorem From.unique (hH : ∀ x y, H x → H y → O.digest x.1 x.2 = O.digest y.1 y.2 → x = y) {r d} (h : From O H r d) :
    ∀ {r' d'}, From O H r' d' → d = d' → r = r' := by
  have ne : label "batch" ≠ label "common" := by decide
  induction h with
  | start hx => intro _ _ h' e; cases h' with
    | start _ => exact e
    | next _ hy => exact absurd (Prod.mk.inj (hH _ _ hx hy (List.ofFn_injective e))).1 ne
  | next _ hx ih => intro _ _ h' e; cases h' with
    | start hy => exact absurd (Prod.mk.inj (hH _ _ hy hx (List.ofFn_injective e.symm))).1 ne
    | next c hy =>
      have := (Prod.mk.inj (hH _ _ hx hy (List.ofFn_injective e))).2
      simp only [List.cons.injEq, and_true] at this
      exact ih c this.1
theorem after_from (hK : Skel p P f fα) (l : List Bytes)
    (hH : ∀ l₀ b, l₀ ++ [b] <+: l → H (label "batch", [p.kid, p.task, b]) ∧ H (label "common", [(p.after O l₀).dg, b])) :
    (p.after O l).stage = .running → From O H (p.after O l).rid (p.after O l).dg := by
  induction l using List.reverseRecOn with
  | nil => intro h; cases h
  | append_singleton l b ih =>
    have ih := ih fun l₀ b' h => hH l₀ b' (h.trans (List.prefix_append _ _))
    obtain ⟨h1, h2⟩ := hH l b List.prefix_rfl
    rw [after_snoc]
    generalize p.after O l = y at ih h2 ⊢
    rcases round_cases O p y b with ⟨e, hr⟩ | ⟨hs, hr⟩ | ⟨hs, hr⟩ | ⟨hs, r, y', h, hr⟩ | ⟨hs, y₁, r, y', h, h', hr⟩ <;> rw [hr]
    · intro h; cases h
    · exact ih
    · intro h; cases h
    · obtain ⟨q, -⟩ := quiet_speak hK h
      intro _
      rw [show y'.rid = _ from q.rid, show y'.dg = _ from q.dg]
      exact .start h1
    · obtain ⟨-, ⟨a, e⟩ | ⟨a, e⟩⟩ := round_adv hK h h' <;> intro _ <;> rw [show y'.rid = _ from a.rid, show y'.dg = _ from e]
      exacts [ih hs, .next (ih hs) h2]
/-- Two helpers of one skeleton that have passed under one digest hold one view. -/
theorem passed_view (hH : ∀ x y, H x → H y → O.digest x.1 x.2 = O.digest y.1 y.2 → x = y) (ok : ∀ V, EchoOk (P.run V))
    (hK : Skel p P f fα) (hK' : Skel p' P f fα) {l l' : List Bytes}
    (h : ∀ l₀ b, l₀ ++ [b] <+: l → H (label "batch", [p.kid, p.task, b]) ∧ H (label "common", [(p.after O l₀).dg, b]))
    (h' : ∀ l₀ b, l₀ ++ [b] <+: l' → H (label "batch", [p'.kid, p'.task, b]) ∧ H (label "common", [(p'.after O l₀).dg, b]))
    (s : (p.after O l).stage = .passed) (s' : (p'.after O l').stage = .passed) (e : (p.after O l).dg = (p'.after O l').dg) :
    (p.after O l).view = (p'.after O l').view := by
  have back {p : Part g α} (hK : Skel p P f fα) {l} (h : ∀ l₀ b, l₀ ++ [b] <+: l → H (label "batch", [p.kid, p.task, b]) ∧
      H (label "common", [(p.after O l₀).dg, b])) (s : (p.after O l).stage = .passed) : ∃ y : Helper g, Going O p P H y ∧ From O H y.rid y.dg ∧
        y.Echoes O p (2 ^ 32 - 1) ∧ y.dg = (p.after O l).dg ∧ (p.after O l).view = y.view ++ [.echoed] := by
    obtain ⟨l₀, b, k, o, hl, hs, hn, -, hv, hp⟩ := after_passed hK l s
    have pre := (List.prefix_append _ _).trans hl
    have sub (l₁ b') (q : l₁ ++ [b'] <+: l₀) := h l₁ b' (q.trans pre)
    have r : P.run (p.after O l₀).view = .echo (k.map f fα) := by rw [hK.run (O := O), hn]; rfl
    have kp : k.map f fα = .pass (fα o) := by
      have := hK.run (O := O) (p.after O l)
      rwa [hv, run_snoc, r, hp] at this
    obtain ⟨bs, n, ln, hw⟩ := (after_far hK pre hs).walk
    obtain rfl : n = 1 := by rw [hv, List.length_append, List.length_singleton] at ln; omega
    have := hw []
    rw [Function.iterate_one, walk_echo r] at this
    exact ⟨_, (after_inv hK l₀ sub).2 hs, after_from hK l₀ sub hs, ⟨hs, k, hn, by rw [stg_map _ f fα, kp]; rfl⟩, (Prod.mk.inj (Prod.mk.inj this).2).1, hv⟩
  obtain ⟨y, g₁, f₁, e₁, d₁, v₁⟩ := back hK h s
  obtain ⟨y', g₂, f₂, e₂, d₂, v₂⟩ := back hK' h' s'
  have d := d₁.trans (e.trans d₂.symm)
  rw [v₁, v₂, view_eq hH ok hK hK' g₁ g₂ e₁ e₂ (f₁.unique hH f₂ d).symm d.symm]
end First
theorem first_skel (y : Party w.c) : Skel (y.first O w j) (batch w.c.geo 0 Key.tapeLen Key.showLen 0 0 (Key.circuit 0 0))
    (0 : Fq →ₗ[Fq] PUnit.{1}) (Option.map (Key.Out1.map (0 : Fq →ₗ[Fq] PUnit.{1}))) := fun σ σ' => by
  have : (y.first O w j).plan σ σ' = batch w.c.geo (At 1 (helperPt j)) Key.tapeLen Key.showLen σ σ' (Key.circuit (At 1 (helperPt j)) σ) := rfl
  rw [this, Check.natural, ← Key.natural.1]
  congr 1 <;> first | exact Subsingleton.elim _ _ | (congr 1 <;> exact Subsingleton.elim _ _)
theorem keyNamed_holds : KeyNamed := by
  intro O K raw c u Ch l m₁ ⟨inj, run, nc⟩ a ha e he m m' s hm hm' y y' h h' eq
  obtain ⟨n, c₁⟩ := (chained (O := O) (K := K) (raw := raw) (u := u) ha m hm).2 h.1
  obtain ⟨n', c₂⟩ := (chained (O := O) (K := K) (raw := raw) (u := u) he m' hm').2 h'.1
  obtain rfl : n = n' := (waits_at (w := u.member a) (good a m) h c₁).trans (waits_at (w := u.member e) (good e m') h' c₂).symm
  obtain ⟨r, d, v⟩ := c₁.unique inj c₂ eq
  refine ⟨r, ?_, v⟩
  have at' {a} (ha : a ∉ Ch) {m} (hm : m <+: l a) (p : (u.after O K raw a m).phase = .middle) : (u.after O K raw a m).one =
      ((u.after O K raw a (l a)).first O (u.member a) a).after O (m₁ a) ∧ (u.after O K raw a m).one.stage = .passed :=
    ⟨((later (w := u.member a) (j := a) rfl hm).one (.inl p)).2.1.symm.trans (run a ha), (fed (w := u.member a) (j := a) rfl m).pass1 (.inl p)⟩
  obtain ⟨o₁, p₁⟩ := at' ha hm h.1
  obtain ⟨o₂, p₂⟩ := at' he hm' h'.1
  rw [show y.one = _ from o₁, show y'.one = _ from o₂]
  rw [o₁] at d p₁
  rw [o₂] at d p₂
  exact passed_view (H := Hashed (g := c.geo) O Ch (fun a => (u.after O K raw a (l a)).first O (u.member a) a) m₁)
    (fun x z hx hz q => by_contra fun ne => nc ⟨x, z, hx, hz, ne, q⟩) (ever_batch _ _ _ _ _ _ _).run (first_skel (w := u.member a) _)
    (first_skel (w := u.member e) _) (fun l₀ b q => ⟨⟨a, ha, l₀, b, q, .inl rfl⟩, ⟨a, ha, l₀, b, q, .inr rfl⟩⟩)
    (fun l₀ b q => ⟨⟨e, he, l₀, b, q, .inl rfl⟩, ⟨e, he, l₀, b, q, .inr rfl⟩⟩) p₁ p₂ d
theorem entered_holds : Entered := by
  intro S O K raw c u Ch l m₁ E Mk said _ _ ap ac log a ha m b hm ph ok
  dsimp +zetaDelta only at *
  have pm : m <+: l a := (List.prefix_append ..).trans hm
  have sh {e} (he : e ∉ Ch) {m'} (p : m' <+: l e) {s} (w : Party.Waits O (u.member e) (u.after O K raw e m') e s) :
      ∃ o, Shape (u.member e) e o (Party.forms O (u.member e) (u.after O K raw e m') e) (Party.node O (u.member e) (u.after O K raw e m') e)
        (if s = 4 then 1 else s + 3) ∧ Party.seals (u.member e) (u.after O K raw e m') = if (if s = 4 then 1 else s + 3) = 4 then 1 else 0 := by
    obtain ⟨n, ch⟩ := (chained (O := O) (K := K) (raw := raw) (u := u) he m' p).2 w.1
    obtain rfl := waits_at (w := u.member e) (good e m') w ch
    exact shape_of (w := u.member e) (good e m') w.1 ch
  refine ⟨fun k nd e he => ?_, fun v k L τ nd rd e he => ?_⟩
  · have w : Party.Waits O (u.member a) (u.after O K raw a m) a 4 := ⟨ph, by rw [nd]⟩
    obtain ⟨m', p', w', d, -⟩ := ac a ha m b 4 hm w ok e he
    obtain ⟨r, v1, v2⟩ := keyNamed_holds O K raw c u Ch l m₁ ap a ha e he m m' 4 pm p' w w' d
    obtain ⟨o, ⟨δ, s'⟩, -⟩ := sh he p' w'
    rw [r, v1, v2]
    exact (log e he m' p' w'.1).1 _ s'
  · have w : Party.Waits O (u.member a) (u.after O K raw a m) a (Party.seals (u.member a) (u.after O K raw a m)) := ⟨ph, by rw [nd]⟩
    obtain ⟨m', p', w', d, z⟩ := ac a ha m b _ hm w ok e he
    obtain ⟨r, v1, v2⟩ := keyNamed_holds O K raw c u Ch l m₁ ap a ha e he m m' _ pm p' w w' d
    obtain ⟨o, s₁, c₁⟩ := sh ha pm w
    obtain ⟨o', s₂, -⟩ := sh he p' w'
    rw [r, v1, v2]
    generalize Party.seals (u.member a) (u.after O K raw a m) = s at *
    have fin {v' k'} (n' : Party.node O (u.member e) (u.after O K raw e m') e = .sealed v' k') (len : v'.length = v.length) :
        (e, Mk ((u.member e).run O) (.taken :: (u.after O K raw e m').one.view ++ (u.after O K raw e m').view) (L e)) ∈ said := by
      rw [z v' k' L τ n' (by rw [len]; exact rd)]
      exact (log e he m' p' w'.1).2 _ _ n'
    have hs : s = 0 ∨ s = 1 := by split_ifs at c₁ <;> omega
    have st : Party.node O (u.member e) (u.after O K raw e m') e ≠ .stop := fun q => by have := w'.2; rw [q] at this; exact this
    rcases hs with rfl | rfl
    · rcases s₁ with s₁ | s₁
      · rcases s₂ with s₂ | s₂
        · exact fin s₂ (by rw [(Plan.sealed.inj (nd.symm.trans s₁)).1]; simp)
        · exact absurd s₂ st
      · cases nd.symm.trans s₁
    · rcases s₁ with ⟨ρ, s₁⟩ | s₁
      · rcases s₂ with ⟨ρ', s₂⟩ | s₂
        · exact fin s₂ (by rw [(Plan.sealed.inj (nd.symm.trans s₁)).1]; simp only [List.length_map, List.length_ofFn])
        · exact absurd s₂ st
      · cases nd.symm.trans s₁
end Refine.GyreHelpedBatch.KeyJoin
