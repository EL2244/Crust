import Refine.Seed.Proof.SessionTop.RareInv
import Refine.Seed.Proof.SessionTop.RareInj
import Refine.Seed.Proof.SessionTop.RareBack

/-! # The mark needs two cells with one digest, or a cell with the digest zero -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.Seed.SessionTop.Proof.Cells

open Aeneas Aeneas.Std varve Classical Common Refine.Seed Refine.Seed.Session Refine.Seed.SessionTop
open _root_.Seed.Session (Plan Env Member Body Ctx Step Inbox Post Part Joins Dealing File dom runOf countedCtx echoCtx)
open _root_.Seed.Session.Real (In Secrets joinList)

variable {Pr : Type} {st : setup.Setup} {G : Given Pr}
variable {vk : Pr ⊕ Party → Vk} {z : Z st G} {T : Posts}
open Refine.Seed.Session.Proof
open _root_.Seed.Session (context)
open _root_.Seed.Session.Real (Signed Counts)

variable {L : List (Cell st G)}
theorem cell_inj (h : ¬ Hit 0 (valOf z T) L) {a b} (ha : a ∈ L) (hb : b ∈ L) (e : valOf z T a = valOf z T b) : a = b :=
  by_contra fun k => h (.inr ⟨a, ha, b, hb, k, e⟩)

theorem number_inj {a b : Option Step} (h : number a = number b) : a = b := by
  rcases a with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> rcases b with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
    first | rfl | cases h

theorem postIn_step {m : Member (model st) (τ st G)} {c j head a} (e : postIn vk z m c j head = some a) :
    (head.getD 0 0 = 2 ∧ ∃ d, a = .id c j d) ∨ (head.getD 0 0 = 5 ∧ ∃ y, a = .fileId c j y) := by
  unfold postIn at e
  dsimp only at e
  split_ifs at e with c1 c2
  · split at e
    · exact .inl ⟨c1.2, _, (Option.some.inj e).symm⟩
    · cases e
  · split at e
    · exact .inr ⟨c2.2, _, (Option.some.inj e).symm⟩
    · cases e

theorem postCell_cases {m : Member (model st) (τ st G)} {c j head a} (e : postCell vk z m c j head = some a) :
    (∃ b, postIn vk z m c j head = some b ∧ a = .inl b) ∨ (tabCell c j head = some a ∧ ∃ b, a = .inr b) := by
  unfold postCell at e
  rcases h : postIn vk z m c j head with _ | b <;> rw [h] at e
  · refine .inr ⟨e, ?_⟩
    change tabCell c j head = some a at e
    unfold tabCell at e
    split_ifs at e
    exact ⟨_, (Option.some.inj e).symm⟩
  · exact .inl ⟨b, rfl, (Option.some.inj e).symm⟩

theorem postCell_some (m : Member (model st) (τ st G)) (c j) {head : List ℕ} (h : head.length < 2 ^ 64) :
    ∃ a, postCell vk z m c j head = some a := by
  unfold postCell tabCell
  rw [dif_pos h]
  cases postIn vk z m c j head <;> exact ⟨_, rfl⟩

theorem head_short (b : Slice U8) (r : Log.Range) : (Log.within (Rust.nats b.val) r).length < 2 ^ 64 := by
  have h1 : (Log.within (Rust.nats b.val) r).length ≤ b.val.length := by
    simp only [Log.within, Rust.nats, List.length_drop, List.length_take, List.length_map]; omega
  have h2 : b.val.length ≤ Usize.max := b.property
  rcases Usize.bounds_eq with h | h <;> rw [h] at h2 <;> simp [U32.max_eq, U64.max_eq] at h2 <;> omega

theorem not_mark (h : ¬ Hit 0 (valOf z T) L) (hm : ∀ a ∈ marks, a ∈ L) {y : Part (model st) (τ st G)}
    (hy : .inl (.part (some y)) ∈ L) (c : y.1.isSome) :
    z.hash (.part (some y)) ∉ [absent z, failing z True, failing z False] := by
  intro k
  simp only [List.mem_cons, List.not_mem_nil, or_false, absent, failing, if_true, if_false] at k
  rcases k with k | k | k
  · cases cell_inj h hy (hm (.inl (.part none)) (by simp [marks])) k
  · cases cell_inj h hy (hm (.inl (.part (some (none, some 0)))) (by simp [marks])) k; cases c
  · cases cell_inj h hy (hm (.inl (.part (some (none, none)))) (by simp [marks])) k; cases c

theorem part_mem {y : F → Option (Part (model st) (τ st G))} {j a} (hj : j ∈ parties st) (h : y j = some a) :
    .inl (.part (some a)) ∈ partCells (G := G) y := List.mem_filterMap.2 ⟨j, hj, by rw [h]; rfl⟩

variable [Fintype Pr] {x : Secrets (frame st G)}
theorem echo_eq (π : Pr) (m : Member (model st) (τ st G)) : echoCtx (qz z x) (ez z x π m.joins) m =
    if (fun h => (m.files h).map ((qz z x).fileId (countedCtx (qz z x) (ez z x π m.joins) m) h)) = fun _ => none then
      countedCtx (qz z x) (ez z x π m.joins) m
    else z.hash (.echoed (countedCtx (qz z x) (ez z x π m.joins) m)
      fun h => (m.files h).map ((qz z x).fileId (countedCtx (qz z x) (ez z x π m.joins) m) h)) := by
  unfold echoCtx
  generalize countedCtx (qz z x) (ez z x π m.joins) m = c
  generalize (fun h => (m.files h).map ((qz z x).fileId c h)) = y
  by_cases k : y = fun _ => none
  · rw [if_pos k]; exact @if_pos _ (_) k _ _ _
  · rw [if_neg k]; exact @if_neg _ (_) k _ _ _
section Context
variable {π ρ : Pr} {m m' : Member (model st) (τ st G)} (hl : m.last = m'.last)
  (e : digestOf G (context (qz z x) (ez z x π m.joins) m) = digestOf G (context (qz z x) (ez z x ρ m'.joins) m'))
include hl e
theorem ctx_eq : context (qz z x) (ez z x π m.joins) m = context (qz z x) (ez z x ρ m'.joins) m' := by
  unfold context at e ⊢
  rw [hl] at e ⊢
  rcases h : m'.last with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> rw [h] at e <;>
    first | rfl | exact congrArg _ e

theorem ctx_same (h : ¬ Hit 0 (valOf z T) L) (h1 : ∀ a ∈ ctxCells z x π m, a ∈ L) (h2 : ∀ a ∈ ctxCells z x ρ m', a ∈ L) :
    (2 ≤ number m'.last → number m'.last ≤ 9 → m.joins = m'.joins) ∧
    (5 ≤ number m'.last → number m'.last ≤ 9 →
      dom (p := model st) () m.counted = dom (p := model st) () m'.counted) := by
  simp only [ctxCells, names, List.forall_mem_cons] at h1 h2
  have R (k : runOf (qz z x) (ez z x π m.joins) m = runOf (qz z x) (ez z x ρ m'.joins) m') : m.joins = m'.joins := by
    have := cell_inj h h1.1 h2.1 k
    exact (Prod.mk.inj (In.run.inj (Sum.inl.inj this))).2
  have C (k : countedCtx (qz z x) (ez z x π m.joins) m = countedCtx (qz z x) (ez z x ρ m'.joins) m') :
      m.joins = m'.joins ∧ dom (p := model st) () m.counted = dom (p := model st) () m'.counted := by
    obtain ⟨k1, k2⟩ := In.counted.inj (Sum.inl.inj (cell_inj h h1.2.1 h2.2.1 k))
    refine ⟨R k1, Finset.filter_congr fun j _ => ?_⟩
    have := congrArg Option.isSome (congrFun k2 j)
    rw [Option.isSome_map, Option.isSome_map] at this
    rw [this]
  have E (k : echoCtx (qz z x) (ez z x π m.joins) m = echoCtx (qz z x) (ez z x ρ m'.joins) m') :
      countedCtx (qz z x) (ez z x π m.joins) m = countedCtx (qz z x) (ez z x ρ m'.joins) m' := by
    rw [echo_eq, echo_eq] at k
    split_ifs at k
    · exact k
    · cases cell_inj h h1.2.1 h2.2.2.1 k
    · cases cell_inj h h1.2.2.1 h2.2.1 k
    · exact (In.echoed.inj (Sum.inl.inj (cell_inj h h1.2.2.1 h2.2.2.1 k))).1
  unfold context at e
  rw [hl] at e
  rcases h : m'.last with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> rw [h] at e <;>
    first
    | exact ⟨fun a b => absurd (And.intro a b) (by decide), fun a b => absurd (And.intro a b) (by decide)⟩
    | exact ⟨fun _ _ => R e, fun a => absurd a (by decide)⟩
    | exact ⟨fun _ _ => (C e).1, fun _ _ => (C e).2⟩
    | exact ⟨fun _ _ => (C (E e)).1, fun _ _ => (C (E e)).2⟩
end Context

theorem point_eq (ok : Ok st G) {j : F} (hj : j ∈ parties st) {ρ : Pr} (e : j.val % 256 = (G.point ρ).val % 256) :
    j = G.point ρ := by
  have := (Params.mem_parties ok.2.1).1 hj
  have := (Params.mem_committee ok.2.1).1 (ok.2.2.2.1 ρ)
  have := ok.2.1.2.1
  exact ZMod.val_injective _ (by omega)

/-- A head whose cell is that of an honest post is this post. -/
theorem same_post (ok : Ok st G) (h : ¬ Hit 0 (valOf z T) L) {π ρ : Pr} {m m' : Member (model st) (τ st G)} {y}
    (bk : Back vk z T x ρ m' y) (h1 : ∀ a ∈ ctxCells z x π m, a ∈ L) (h2 : ∀ a ∈ ctxCells z x ρ m', a ∈ L)
    {j : F} (hj : j ∈ parties st) {head : List ℕ} (hb : ∀ v ∈ head, v < 256) (hl : head.getD 0 0 = number m.last)
    {s : Log.Message} (hs : Log.Proof.Formed st.n.val head → s.parts = Log.digestsIn head (head.getD 1 0) ∧
      s.body = head.drop (2 + 48 * head.getD 1 0)) {a}
    (e₀ : postCell vk z m (digestOf G (context (qz z x) (ez z x π m.joins) m)) j.val head = some a)
    (e₁ : postCell vk z m' (digestOf G y.1) (G.point ρ).val (headOf vk z T m' ρ y) = some a) :
    j = G.point ρ ∧ y.1 = context (qz z x) (ez z x π m.joins) m ∧ readUp vk z T m π j s = some y.2.1 := by
  obtain ⟨b1, b2, b3, b4, b5⟩ := bk
  rcases postCell_cases e₀ with ⟨u, e, rfl⟩ | ⟨e, u, rfl⟩ <;> rcases postCell_cases e₁ with ⟨u', e', k⟩ | ⟨e', u', k⟩
  · cases k
    obtain ⟨f, r⟩ := postIn_read (T := T) ok.2.1 e hl
    have r := r π s (hs f).1 (hs f).2
    have r' := (postIn_read (T := T) ok.2.1 e' b4).2 ρ ⟨0, _, _, [], none, false⟩ rfl rfl
    have w := b5 m' ρ ⟨0, _, _, [], none, false⟩ rfl (fun _ _ => rfl) (fun _ _ => rfl) rfl rfl
    rw [ZMod.natCast_zmod_val] at r
    rw [ZMod.natCast_zmod_val, w] at r'
    have l : m.last = m'.last := number_inj (by
      rw [← hl, ← b4]
      rcases postIn_step e with ⟨s1, _, s2⟩ | ⟨s1, _, s2⟩ <;> rcases postIn_step e' with ⟨t1, _, t2⟩ | ⟨t1, _, t2⟩
      · rw [s1, t1]
      · cases s2.symm.trans t2
      · cases s2.symm.trans t2
      · rw [s1, t1])
    rcases r with ⟨d, r1, r2⟩ | ⟨d, r1, r2⟩ <;> rcases r' with ⟨d', t1, t2⟩ | ⟨d', t1, t2⟩
    · obtain ⟨k1, k2, rfl⟩ := In.id.inj (r1.symm.trans t1)
      exact ⟨k2, by rw [b1] at k1 ⊢; exact (ctx_eq l k1).symm, r2.trans t2.symm⟩
    · cases r1.symm.trans t1
    · cases r1.symm.trans t1
    · obtain ⟨k1, k2, rfl⟩ := In.fileId.inj (r1.symm.trans t1)
      exact ⟨k2, by rw [b1] at k1 ⊢; exact (ctx_eq l k1).symm, r2.trans t2.symm⟩
  · cases k
  · cases k
  · obtain ⟨k1, k2, rfl⟩ := tabCell_inj hb b2 e e'
    obtain rfl := point_eq ok hj k2
    have l := number_inj (hl.symm.trans b4)
    rw [b1] at k1
    have c := ctx_same l k1 h h1 h2
    exact ⟨rfl, b1.trans (ctx_eq l k1).symm, b5 m π s l c.1 c.2 (hs b3).1 (hs b3).2⟩

variable (vk z T) in
/-- Where a signed message comes from: a head outside the session's joins and roots, or an honest post. -/
def Made (g : Ghost x) (L : List (Cell st G)) (r : (Pr ⊕ Party) × Msg) : Prop := r.2.1 = Log.context →
  (∃ b c j head, r.1 = .inr b ∧ (∀ v ∈ head, v < 256) ∧
    ¬ (c = dig st.sid ∧ (head.getD 0 0 = 1 ∨ head.getD 0 0 = 10)) ∧
    ∃ a ∈ tabCell c j head, a ∈ L ∧ r.2.2 = Log.bytesOf (valOf z T a)) ∨
  ∃ ρ m y, (ρ, y.1, y.2.1) ∈ g.σ.log ∧ r.1 = (toSign vk z T m ρ y).1 ∧
    r.2.2 = Log.bytesOf ((reading vk z T m).post (digestOf G y.1) (G.point ρ).val (headOf vk z T m ρ y)) ∧
    Back vk z T x ρ m y ∧ (∀ a ∈ ctxCells z x ρ m, a ∈ L) ∧
    ∀ a ∈ postCell vk z m (digestOf G y.1) (G.point ρ).val (headOf vk z T m ρ y), a ∈ L

theorem Made.mono {g g' : Ghost x} {M r} (h : Made vk z T g L r) (e : ∀ a ∈ g.σ.log, a ∈ g'.σ.log)
    (e' : ∀ a ∈ L, a ∈ M) : Made vk z T g' M r := fun k => (h k).imp
  (fun ⟨b, c, j, u, a1, a2, a3, a, a4, a5, a6⟩ => ⟨b, c, j, u, a1, a2, a3, a, a4, e' a a5, a6⟩)
  fun ⟨ρ, m, y, a1, a2, a3, a4, a5, a6⟩ => ⟨ρ, m, y, e _ a1, a2, a3, a4, fun a k => e' a (a5 a k), fun a k => e' a (a6 a k)⟩

variable (ok : Ok st G) {sd : Pr ⊕ Party → Key} (hvk : vk = keysOf G sd) (ap : Apart st G vk) {g : Ghost x}
  (hg : Inv g) (kept : ∀ r ∈ g.signed, Made vk z T g L r) {c : CCall st G}
  (h : ¬ Hit 0 (valOf z T) (cells vk z T g c ++ L))
include ok hvk ap hg kept h

theorem kept_play (real sd') : ∀ r ∈ (play vk z T g real sd' c).2.signed,
    Made vk z T (play vk z T g real sd' c).2 (cells vk z T g c ++ L) r := by
  change ∀ r ∈ (moved vk z T g (fun _ _ => False) c).signed,
    Made vk z T (strip (moved vk z T g (fun _ _ => False) c)) _ r
  have old {g' : Ghost x} (e : ∀ a ∈ g.σ.log, a ∈ g'.σ.log) (r) (hr : r ∈ g.signed) :
      Made vk z T g' (cells vk z T g c ++ L) r := (kept r hr).mono e fun _ => List.mem_append_right _
  rcases moved_cases (vk := vk) (z := z) (T := T) (g := g) (fun _ _ => False) c with
    ⟨-, e1, e2⟩ | ⟨π, b, m, y, rfl, o, -, e1, e2⟩
  · rw [e2]
    intro r hr
    rcases List.mem_append.1 hr with hr | hr
    swap
    · exact old (fun a k => e1 ▸ k) r hr
    obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.1 (Option.mem_toList.1 hr)
    cases c with
    | sign a w k =>
      obtain ⟨k, hu⟩ := Option.ite_none_right_eq_some.1 hu
      cases hu
      exact fun e => absurd e k.1
    | signPost a d j head k =>
      obtain ⟨k, hu⟩ := Option.ite_none_right_eq_some.1 hu
      cases hu
      have e : tabCell (st := st) (G := G) d j head = some _ := dif_pos k.1
      refine fun _ => .inl ⟨a, d, j, head, rfl, k.2.1, k.2.2, _, e, List.mem_append_left _ ?_, ?_⟩
      · exact Option.mem_toList.2 e
      · dsimp only
        rw [tabled_eq z, e]; rfl
    | _ => cases hu
  · rw [e2]
    intro r hr
    rcases List.mem_cons.1 hr with rfl | hr
    swap
    · exact old (fun a k => e1 ▸ List.mem_cons_of_mem _ k) r hr
    obtain ⟨k, ms, -, e⟩ := outcome_post o
    obtain ⟨b1, b2⟩ := back (T := T) ok hvk ap (good_post ok.2.1 (nats_byte _) (hg π) o) k e
    have out : ∀ a ∈ outCells vk z T x π (.post m y), a ∈ cells vk z T g (.round π b) ++ L := fun a k =>
      List.mem_append_left _ (List.mem_append_right _ (o ▸ k))
    refine fun _ => .inr ⟨π, m, y, e1 ▸ List.mem_cons_self, rfl, rfl, b2 fun j a ha => not_mark h (fun u k => ?_)
      (out _ ?_) (b1 j a ha).2, fun a k => out a ?_, fun a k => out a ?_⟩
    · simp only [cells, List.mem_append, k, true_or]
    · exact List.mem_append_left _ (List.mem_append_left _ (part_mem (b1 j a ha).1 ha))
    · exact List.mem_append_left _ (List.mem_append_right _ k)
    · exact List.mem_append_right _ (Option.mem_toList.2 k)

theorem not_met : ¬ MetAt vk z T g c := by
  have hs := ok.2.1
  have zero {a} (ha : a ∈ cells vk z T g c ++ L) {m : Member (model st) (τ st G)} {d j u}
      (e : valOf z T a = (reading vk z T m).post d j u) (k : ∀ a ∈ postCell vk z m d j u, a ∈ L) :
      postCell vk z m d j u = some a := by
    rw [post_eq] at e
    rcases w : postCell vk z m d j u with _ | a' <;> rw [w] at e
    · exact absurd (.inl ⟨a, ha, e⟩) h
    · exact congrArg some (cell_inj h (List.mem_append_right _ (k a' w)) ha e.symm)
  cases c with
  | fix t b =>
    rintro ⟨j, hj, n, k⟩
    have hp := (Params.mem_parties hs).2 ((Params.mem_committee hs).1 hj)
    generalize hδ : z.hash (.root t) = δ at n k
    have bt : ∀ v ∈ [10, 0] ++ Log.bytesOf δ, v < 256 := fun v w => by
      rcases List.mem_append.1 w with w | w
      · simp at w; omega
      · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 w; exact (δ i).isLt
    have e : tabCell (st := st) (G := G) (dig st.sid) j.val ([10, 0] ++ Log.bytesOf δ) = some _ :=
      dif_pos (by rw [List.length_append, Log.Proof.bytesOf_length]; decide)
    generalize (Sum.inr _ : Cell st G) = a at e
    have ha : a ∈ cells vk z T g (.fix t b) ++ L :=
      List.mem_append_left _ (List.mem_filterMap.2 ⟨j, hp, hδ ▸ e⟩)
    have v : tabled T (dig st.sid) j.val ([10, 0] ++ Log.bytesOf δ) = valOf z T a := by rw [tabled_eq z, e]; rfl
    rcases kept _ k rfl with ⟨_, d, i, u, -, a2, a3, a', a4, a5, a6⟩ | ⟨ρ, m, y, a1, -, a3, a4, -, a6⟩
    · obtain rfl := cell_inj h ha (List.mem_append_right _ a5) (v.symm.trans (Params.bytesOf_inj a6))
      obtain ⟨rfl, -, rfl⟩ := tabCell_inj bt a2 e a4
      exact a3 ⟨rfl, .inr rfl⟩
    · have w := zero ha (v.symm.trans (Params.bytesOf_inj a3)) a6
      obtain ⟨b1, b2, -, b4, b5⟩ := a4
      rcases postCell_cases w with ⟨u, -, rfl⟩ | ⟨w, -⟩
      · unfold tabCell at e
        split_ifs at e
        cases e
      obtain ⟨-, k2, k3⟩ := tabCell_inj bt b2 e w
      obtain rfl := point_eq ok hp k2
      have l : m.last = some .show := number_inj (by rw [← b4, ← k3]; rfl)
      have r := b5 m ρ ⟨0, _, _, [], none, false⟩ rfl (fun _ _ => rfl) (fun _ _ => rfl) rfl rfl
      rw [← k3, readUp] at r
      have dr : ([10, 0] ++ Log.bytesOf δ).drop (2 + 48 * ([10, 0] ++ Log.bytesOf δ).getD 1 0) = Log.bytesOf δ := by simp
      rw [dr, Params.read_show (show (down vk z m).last = _ from l)] at r
      refine n ⟨hj, .inr ⟨ρ, rfl, rfl, ?_⟩⟩
      rw [b1, context, l, ← Option.some.inj r] at a1
      exact a1
  | round π b =>
    have hb := nats_byte b.val
    have hc : ∀ a ∈ ctxCells z x π (g.σ.mem π), a ∈ cells vk z T g (.round π b) ++ L := fun a k => by
      simp only [cells, List.mem_append, k, true_or, or_true]
    have head (e) (he : e ∈ (Log.entriesFrom (Rust.nats b.val) 0).getD []) : ∃ a ∈ cells vk z T g (.round π b) ++ L,
        postCell vk z (g.σ.mem π) (contextAt z π g) (e.sender % 256) (Log.within (Rust.nats b.val) e.head) = some a := by
      obtain ⟨a, ha⟩ := postCell_some (vk := vk) (z := z) (g.σ.mem π) (contextAt z π g) (e.sender % 256) (head_short b e.head)
      have : a ∈ headCells vk z (g.σ.mem π) (contextAt z π g) (Rust.nats b.val) := List.mem_filterMap.2 ⟨e, he, ha⟩
      exact ⟨a, by simp only [cells, List.mem_append, this, true_or, or_true], ha⟩
    rintro (⟨l, j, d, es, he, u, hu, v, hv, rfl, k1, k2, k3, k4⟩ | ⟨ms, hms, ⟨y, y1, y2, y3⟩ | ⟨j, y, y1, s, y2, n, a, y3, y4⟩⟩)
    · have lt := Nat.mod_eq_of_lt (Log.Proof.entries_sender hb he u hu)
      obtain ⟨a, a1, a2⟩ := head u (by rw [he]; exact hu)
      obtain ⟨a', a3, a4⟩ := head v (by rw [he]; exact hv)
      rw [lt] at a2
      rw [k1, lt] at a4
      have k5 := k3.trans k4.symm
      change (reading vk z T _).post _ _ _ = (reading vk z T _).post _ _ _ at k5
      rw [post_eq, post_eq, a2, a4] at k5
      obtain rfl := cell_inj h a1 a3 k5
      exact k2 (postCell_inj hs (hg π) (by rcases l with l | l <;> rw [l] <;> decide) (Log.Proof.within_lt hb _)
        (Log.Proof.within_lt hb _) a2 a4)
    · have party {j a} (k : inboxUp vk z T (g.σ.mem π) π ms j = some a) : j ∈ parties st := by
        obtain ⟨-, s, k, -⟩ := inboxUp_some k
        exact (message_entry hs hb hms k).1
      have inb : ∀ a ∈ inCells (g.σ.mem π) (inboxUp vk z T (g.σ.mem π) π ms), a ∈ cells vk z T g (.round π b) ++ L :=
        fun a k => by
          rw [Option.mem_def] at hms
          simp only [cells, List.mem_append, hms, Option.map_some, Option.getD_some, k, true_or, or_true]
      refine not_mark h (fun u k => by simp only [cells, List.mem_append, k, true_or]) ?_ y1 y2
      rcases y3 with ⟨j, a, w, k⟩ | ⟨m, o, j, k1, k2⟩ | ⟨j, a, w, l, r, k, k1, k2, k3, rfl⟩
      · exact inb _ (List.mem_append_left _ (part_mem (party k) (by rw [k]; rfl)))
      · obtain ⟨k, _, -, e⟩ := outcome_post k1
        have := (back (T := T) ok hvk ap (good_post hs hb (hg π) k1) k e).1 j y k2
        refine List.mem_append_left _ (List.mem_append_right _ ?_)
        rw [k1]
        exact List.mem_append_left _ (List.mem_append_left _ (part_mem this.1 k2))
      · refine inb _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨j, party k1, ?_⟩))
        rw [k1]
        exact part_mem (j := l) (by_contra fun w => by rw [(hg π).within.joins l w] at k3; cases k3)
          (by rw [k2, Option.bind_some, k3]; rfl)
    · obtain ⟨-, s', w, rd⟩ := inboxUp_some y1
      obtain rfl : s = s' := Option.some.inj (y2.symm.trans w)
      obtain ⟨hp, -, e, he, k1, k2, k3, k4⟩ := message_entry hs hb hms w
      obtain ⟨u, u1, u2⟩ := head e he
      rw [k1] at u2
      rw [post_eq, u2] at k2
      rcases kept _ y4 rfl with ⟨_, d, i, v, rfl, a2, a3, a', a4, a5, a6⟩ | ⟨ρ, m, o, a1, a2, a3, a4, a5, a6⟩
      · obtain rfl := cell_inj h u1 (List.mem_append_right _ a5) (k2.symm.trans (Params.bytesOf_inj a6))
        have l : (g.σ.mem π).last = some .join := by_contra fun l => by
          rw [holder, if_neg l] at y3
          obtain ⟨_, -, y3⟩ := Option.map_eq_some_iff.1 y3
          cases y3
        rcases postCell_cases u2 with ⟨_, -, rfl⟩ | ⟨u2, -⟩
        · unfold tabCell at a4
          split_ifs at a4 <;> cases a4
        obtain ⟨rfl, -, rfl⟩ := tabCell_inj (Log.Proof.within_lt hb _) a2 u2 a4
        refine a3 ⟨?_, .inl (by rw [k3, l]; rfl)⟩
        rw [contextAt, context, l]; rfl
      · obtain ⟨rfl, c1, c2⟩ := same_post ok h a4 hc (fun a k => List.mem_append_right _ (a5 a k)) hp
          (Log.Proof.within_lt hb _) k3 k4 u2 (zero u1 (k2.symm.trans (Params.bytesOf_inj a3)) a6)
        rw [c1, ← Option.some.inj (rd.symm.trans c2)] at a1
        refine n ?_
        unfold Counts
        split_ifs with l
        · refine ⟨ok.2.2.2.1 ρ, .inr ⟨ρ, rfl, rfl, ?_⟩⟩
          rw [context, l] at a1
          exact a1
        · rw [holder, if_neg l] at y3
          obtain ⟨ρ', y6, rfl⟩ := Option.map_eq_some_iff.1 y3
          obtain ⟨k, y7, y5⟩ := Option.bind_eq_some_iff.1 y6
          obtain rfl : ρ' = ρ := by
            dsimp only [toSign] at a2
            split_ifs at a2
            exact Sum.inl.inj a2
          refine ⟨k, y7, fun ρ k' => .inr ?_⟩
          rw [k'] at y5
          obtain rfl := Option.some.inj y5
          exact ⟨rfl, a1⟩
  | _ => exact id

end Refine.Seed.SessionTop.Proof.Cells
