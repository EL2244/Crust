import Refine.GyreHelpedBatch.Proof.Play.Hashed.CodeFrame
import Refine.GyreHelpedBatch.Proof.Play.Hashed.NumbersStep
/-! # A new helper -/
noncomputable section
namespace Refine.GyreHelpedBatch.Play.Hashed
open Aeneas Aeneas.Std Result Rust Classical Finset Function Common _root_.GyreHelped _root_.GyreHelped.Engine
open Refine.GyreHelped hiding State Ask Log Links game Carries Unforgeable Forger Request Name Stage Point Inp Query Table chance liftCost Lifts look chain Names signers act UnforgeableRO
open gyre_helped hiding Ext
open gyre_helped.wire (Abort)
open List (ofFn)
open Polynomial hiding X
variable {c : Scene} {D : Lot c} {ω : Table c.p lock} {k k' : Notes c} {B B' : Back c} {t t' : Trace c} {τ : Bool}

theorem begin_grows {q v} (h : Go D.u τ (step ω D.zero q (k, B)) t (v, k', B') t') : Grows t t' := steady_grows.step _ _ _ _ _ _ _ h
/-- A request that changes neither the book nor the model's side. -/
theorem begin_same (m : Mirror D ω k t B) (cm : Shared D ω k t B k t' B) (gr : Grows t t') : Mirror D ω k t' B :=
  ⟨cm.numbered, cm.solid, cm.noted, cm.counts, cm.seen, m.cells, fun C' le => let g := m.good C' le
    ⟨g.reach, g.procs, g.labels.frame (fun _ _ => .rfl) rfl rfl (.refl _) (.refl _) (fun _ _ _ _ => rfl) gr, g.signers⟩⟩
theorem begin_honest {ω : Table c.p lock} {s : Rec c} (r : Reach ω s) {n : ℕ} {m : Proc c.p c.k} {j} (h1 : s.batches[n]? = some m)
    (h3 : m.party = .inl j) : j ∉ c.Ch := by
  obtain ⟨j', e1, e2, -⟩ := (Reached.basic r).batches n _ h1
  exact Sum.inl.inj (h3.symm.trans e1) ▸ e2
theorem begin_num (j : Fin c.M) : number (le 4 j.val) = j := by rw [number_le, Nat.mod_eq_of_lt (by have := helper_lt j; omega)]
theorem begin_pair (j : Fin c.M) (x y z : Common.Bytes) : pairOf c (label "nonce", [x, le 4 j, y, z]) = some (.inl j, .inl j) := by
  have d1 : label "nonce" ≠ label "deal" := by decide
  have d2 : label "nonce" ≠ label "echo" := by decide
  simp only [pairOf, d1, d2, if_false, if_true, List.getD_cons_succ, List.getD_cons_zero, begin_num, j.2, dif_pos, Option.bind_some, Option.map_some]
/-- The nonce that the book drew is the crate's. -/
theorem begin_nonce (S : D.Sound) {e : Entry c} (hj : e.j ∉ c.Ch) (A) : (e.part D.key A).nonce D.O = nonceOf' D e :=
  congrArg ofFn (eq_of_heq (S.hid e.r (.dig (label "nonce", [zeroKey, le 4 e.j, ofFn (c.seed (.inl e.given.1)), ofFn e.given.2]))
    (.inl e.j) (.inl e.j) (begin_pair _ _ _ _) hj hj)).symm

theorem begin_start [Wide] (D : Lot c) (j r tk hq) : Step D (.inl ⟨.start j r tk, hq⟩) := by
  intro τ ω k B t v k' B' t' m go nb
  have cm := num_step m go nb
  have gr := begin_grows go
  obtain ⟨t₁, t₂, -, sv, -⟩ := go_step go
  have hk₀ (st : State c) (cd : Coded D ω k st B) : helperKey GyreHelped.expand slots ω st.record j r =
      helperKey GyreHelped.expand slots (tableOf ω B.C) B.s j r := cd.keys.helperKey j r
  have refuse (e1 : v = none) (e2 : k' = k) (e3 : B' = B) (no : j ∈ c.Ch ∨ helperKey GyreHelped.expand slots (tableOf ω B.C) B.s j r = none ∨
      2 ^ 255 ≤ k.helpers) : Mirror D ω k' t' B' ∧ (τ = true → D.Sound → ¬ t'.twice → ∀ st y, Coded D ω k st B →
        host D.key D.g ω (.inl ⟨.start j r tk, hq⟩) st = pure y → y.2.void ∨ (y.1 = v ∧ Coded D ω k' y.2 B')) := by
    subst e1 e2 e3
    refine ⟨begin_same m cm gr, fun _ _ _ st y cd e => .inr ?_⟩
    simp only [host] at e
    rw [if_pos (by rw [hk₀ st cd, cd.counts.1]; exact no)] at e
    obtain rfl := Common.Prog.ret.inj e
    exact ⟨rfl, cd⟩
  change Go _ _ (serveT _ (shim D.zero (.inl ⟨.start j r tk, hq⟩) k) B) _ _ _ at sv
  simp only [shim] at sv
  split_ifs at sv with cap
  · obtain ⟨e, rfl, -⟩ := serves_pure.1 sv
    cases e; exact refuse rfl rfl rfl (.inr (.inr cap))
  obtain ⟨u, B₁, t₃, g1, g2⟩ := serves_bind.1 sv
  have g0 := serves_play.1 g1
  obtain ⟨eC, g1⟩ := (go_back rfl rfl).1 g0
  obtain ⟨e, eT, -⟩ := serves_pure.1 g1
  obtain ⟨s₁, T₁, C₁⟩ := B₁
  dsimp only at eC e eT
  subst eC eT
  have none (e1 : (none, B.s) = (u, s₁)) (no : j ∈ c.Ch ∨ helperKey GyreHelped.expand slots (tableOf ω B.C) B.s j r = none) :
      Mirror D ω k' t' B' ∧ (τ = true → D.Sound → ¬ t'.twice → ∀ st y, Coded D ω k st B →
        host D.key D.g ω (.inl ⟨.start j r tk, hq⟩) st = pure y → y.2.void ∨ (y.1 = v ∧ Coded D ω k' y.2 B')) := by
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e1
    obtain ⟨e, rfl, -⟩ := serves_pure.1 g2
    cases e; exact refuse rfl rfl rfl (no.imp_right .inl)
  rcases ho : helperKey GyreHelped.expand slots (tableOf ω B.C) B.s j r with _ | o <;> rw [ho] at e
  · exact none e (.inr ho)
  dsimp only at e
  have len : B.s.batches.length < 2 ^ 255 := m.counts.1 ▸ not_le.1 cap
  split_ifs at e with fine
  swap
  · exact none e (.inl (by_contra fun hj => fine ⟨hj, len.trans (Nat.pow_lt_pow_right (by decide) (by decide))⟩))
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
  obtain ⟨ν, B₂, t₄, g3, g4⟩ := serves_bind.1 g2
  obtain ⟨rfl, rfl, -⟩ := go_keep g3
  obtain ⟨e, rfl, -⟩ := serves_pure.1 g4
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
  have hj : j ∉ c.Ch := fine.1
  have ex := (m.solid.back g0).2
  clear go g0 g1 g2 g3 g4 sv none refuse e
  generalize hn : B.s.batches.length = n at *
  let e₀ : Entry c := ⟨j, r, c.size tk, 0, .new _, [], [], n, tk⟩
  let s' : Rec c := { B.s with batches := B.s.batches ++ [Proc.start (.inl j) r (c.size tk) (o.rho, o.t)] }
  have zk : ofFn (D.zero r (.inl j) (.inl j)) = zeroKey := by
    rw [Lot.zero, keysOf, if_neg (by simpa [Role.Bad] using hj)]; rfl
  have free : k.procs n = Option.none := by
    rcases hk : k.procs n with _ | e
    · rfl
    · have := (m.numbered.procs n e hk).1; rw [m.counts.1, hn] at this; omega
  have key (C') : helperKey GyreHelped.expand slots (tableOf ω C') B.s j r = some o :=
    ((keyAgree_tableOf (ω := ω) (C := C') (C' := B.C) r).helperKey_eq GyreHelped.expand slots B.s j).trans ho
  have top : s'.batches[n]? = some (Proc.start (.inl j) r (c.size tk) (o.rho, o.t)) := by rw [← hn]; simp [s']
  have old (i) (hi : (k.procs i).isSome) : s'.batches[i]? = B.s.batches[i]? := by
    obtain ⟨e, he⟩ := Option.isSome_iff_exists.1 hi
    exact List.getElem?_append_left (m.counts.1 ▸ (m.numbered.procs i e he).1)
  refine ⟨⟨cm.numbered, cm.solid, cm.noted, cm.counts, cm.seen, fun ρ a b d e h => (m.cells ρ a b d e h).imp fun _ h => h.mono cm.stable,
    fun C' le => ?_⟩, fun _ S _ st y cd e => ?_⟩
  · have g := m.good C' le
    refine ⟨cm.solid.later le, ⟨fun i e₁ he => ?_, g.procs.echoes⟩, g.labels.frame (fun _ _ => .rfl) rfl rfl cm.stable (.refl _) (fun _ _ _ _ => rfl) gr,
      g.signers.frame g.reach ex cm.stable rfl rfl rfl rfl rfl rfl ⟨rfl, rfl, rfl⟩⟩
    by_cases hi : i = n
    · subst hi
      have he' : update k.procs i (some e₀) i = some e₁ := he
      rw [update_self] at he'
      obtain rfl := Option.some.inj he'
      refine ⟨_, o, top, helperKey_stable _ _ _ ex (fun y hy => (g.reach.core.key y hy).counted) (key C'), ⟨rfl, rfl, rfl, rfl⟩,
        ⟨rfl, rfl, len, ?_⟩, fun _ => ⟨rfl, rfl⟩, by simp [e₀, Helper.new], ⟨by simp [e₀, Helper.new], by simp [e₀, Helper.new]⟩, fun u => ?_⟩
      · rw [List.find?_append, List.find?_eq_none.2 fun z hz hz' => ?_]
        · rw [Option.none_or, List.find?_cons_of_pos (by simp)]
          exact congrArg (fun z => some (ofFn (D.u (.hid r (.dig (label "nonce", [z, Rust.le 4 j, ofFn (c.seed (.inl i)), ofFn tk]))) : Common.Dig))) zk
        · obtain ⟨-, e, he, -⟩ := m.numbered.made z.1 z.2 hz
          rw [of_decide_eq_true hz', free] at he; cases he
      · refine ⟨by simp [e₀], fun hs => ?_⟩
        obtain ⟨a, lab, h1, h2, -⟩ := g.reach.core.spent _ _ hs
        obtain ⟨-, y, hy, -⟩ := g.reach.core.said _ _ h1
        have := (State.member_spec hy).1
        rw [h2, ← hn] at this
        simp at this
    · exact (g.procs.ok i e₁ ((update_of_ne hi _ _).symm.trans he)).frame g.reach ex
        (old i (by rw [show k.procs i = some e₁ from (update_of_ne hi _ _).symm.trans he]; rfl))
        (fun _ => .rfl) cm.stable (.refl _) (.refl _)
  simp only [host] at e
  have hh : st.helpers = n := cd.counts.1.trans (m.counts.1.trans hn)
  have ho' : helperKey GyreHelped.expand slots ω st.record j r = some o := (hk₀ st cd).trans ho
  rw [if_neg (by rw [ho', hh]; exact fun h => h.elim hj fun h => h.elim nofun (not_le.2 len)), hh] at e
  obtain rfl := Common.Prog.ret.inj e
  rcases hp : some? (IsPublic · (c.setting r (o.rho, o.t))) with _ | pub
  · left
    rw [perform, some?_ok (show @act c D.key (calls (oraclesOf D.g)) ω st.record (.helper n e₀ Option.none []) (.start j r tk) st.code =
      ok (Option.none, st.code) by simp only [act, ho', hp])]
    exact .inr ((cd.parties _ (.refl _)).noProc n free)
  right
  have hp' : IsPublic pub (c.setting r (o.rho, o.t)) := some?_spec (R := (IsPublic · (c.setting r (o.rho, o.t)))) hp
  obtain ⟨sk, es, hs⟩ := some?_exists (R := (IsHelperKey · (helperOf D.key j r o)))
    (exists_helperKey _ (fun _ => by simp [helperOf]) fun _ => by simp [helperOf])
  obtain ⟨z, ez, z1, z2, z3, z4, z5⟩ := WP.spec_imp_exists (begin_spec (key := D.key) (e := e₀) (O' := D.O) hp' hs)
  have call : @act c D.key (calls (oraclesOf D.g)) ω st.record (.helper n e₀ Option.none []) (.start j r tk) st.code =
      ok (Option.none, { st.code with procs := update st.code.procs n (some z) }) := by
    simp only [act, ho', hp]
    erw [es]
    simp only [need, bind_tc_ok]
    erw [ez]
    rw [bind_tc_ok]
  rw [perform, some?_ok call]
  refine ⟨rfl, ⟨cd.live.1, fun h => h.elim cd.live.2 (by simp)⟩, ⟨cd.keys.same, cd.keys.said⟩, ⟨congrArg (· + 1) cd.counts.1, cd.counts.2⟩,
    cd.coins.frame cm.stable (.refl _) fun _ _ => rfl, cd.cells.frame cm.stable, cd.masks.frame cm.stable fun _ _ _ _ => rfl,
    cd.pads.frame cm.stable ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩,
    cd.logs.frame cm.stable rfl rfl (List.Subset.refl _) (List.Subset.refl _), fun C' le => ?_⟩
  refine (cd.parties C' le).frame (m.good C' le) ex cm.stable (.refl _) (some n) Option.none
    (fun i hi => ⟨update_of_ne (fun e => hi (congrArg some e)) _ _, update_of_ne (fun e => hi (congrArg some e)) _ _, old i⟩)
    (fun _ _ _ => ⟨rfl, rfl⟩) (fun i hi => ?_) (by simp)
  obtain rfl : n = i := Option.some.inj hi
  refine ⟨fun e₁ he mm o' h1 h2 => ⟨z, update_self .., ?_⟩, by simp⟩
  have he' : update k.procs n (some e₀) n = some e₁ := he
  rw [update_self] at he'
  obtain rfl := Option.some.inj he'
  obtain rfl : o = o' := Option.some.inj ((helperKey_stable _ _ _ ex (fun y hy => ((m.good C' le).reach.core.key y hy).counted) (key C')).symm.trans h2)
  exact ⟨z1 ▸ hp', z2 ▸ hs, z4, z5, fun _ => rfl, by simp [z3]⟩
end Refine.GyreHelpedBatch.Play.Hashed
