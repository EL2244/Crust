import Sylvanite.Proof.Math.Final.World
import Sylvanite.Proof.Math.Final.Early
/-! The worlds under a fixed hash function: closed forms, invariants and a relational rule. -/
open ENNReal
namespace Sylvanite.Final
open Model
open Sylvanite.Comp hiding pure
variable {Q : Type} {R : Q → Type} {Leak : Type}

/-! ### Keys drawn early -/

/-- `n` independent draws. -/
noncomputable def iid {K : Type} (d : PMF K) : ℕ → PMF (List K)
  | 0 => PMF.pure []
  | n + 1 => d.bind fun k => (iid d n).map (k :: ·)

theorem iid_snoc {K : Type} (d : PMF K) (n : ℕ) :
    iid d (n + 1) = (iid d n).bind fun l => d.map fun k => l ++ [k] := by
  induction n with
  | zero => simp [iid, PMF.map, Function.comp_def]
  | succ n ih =>
    rw [iid, ih]
    conv_rhs => rw [← ih, iid]
    simp only [PMF.map_bind, PMF.bind_bind, PMF.bind_map, PMF.map_comp, Function.comp_def,
      List.cons_append]

theorem run_iid {G σ K α : Type} {RG : G → Type} {h : ∀ q, σ → PMF (RG q × σ)}
    {g : List K → ∀ q, σ → PMF (RG q × σ)} (idx : σ → ℕ) (d : PMF K) {w : G → ℕ}
    (h0 : ∀ q s, w q = 0 → (∀ all, g all q s = h q s) ∧ ∀ o ∈ (h q s).support, idx o.2 = idx s)
    (h1 : ∀ q s, w q ≠ 0 → w q = 1 ∧ ∃ F : K → PMF (RG q × σ), h q s = d.bind F ∧
      (∀ all k, all[idx s]? = some k → g all q s = F k) ∧
      ∀ k, ∀ o ∈ (F k).support, idx o.2 = idx s + 1)
    {c : Comp G RG α} {n : ℕ} (hc : c.Cost w n) (s : σ) (pre : List K) (hp : pre.length = idx s) :
    c.run h s = (iid d n).bind fun rest => c.run (g (pre ++ rest)) s := by
  induction hc generalizing s pre with
  | pure a n => simp
  | sample p k n _ ih =>
    simp only [run_sample]
    rw [PMF.bind_comm]
    exact congrArg _ (funext fun b => ih b s pre hp)
  | query q k n _ ih =>
    simp only [run_query]
    by_cases hw : w q = 0
    · obtain ⟨e, hi⟩ := h0 q s hw
      simp only [hw, zero_add, e]
      rw [PMF.bind_comm]
      exact bind_congr_support _ fun o ho => ih _ _ pre (hp.trans (hi o ho).symm)
    · obtain ⟨e, F, hF, hg, hi⟩ := h1 q s hw
      rw [e, add_comm, iid, hF, PMF.bind_bind, PMF.bind_bind]
      refine congrArg _ (funext fun a => ?_)
      rw [PMF.bind_map]
      simp only [Function.comp_def]
      have : ∀ rest, g (pre ++ a :: rest) q s = F a := fun rest => hg _ _ (by simp [← hp])
      simp only [this]
      rw [PMF.bind_comm]
      refine bind_congr_support _ fun o ho => ?_
      rw [ih _ _ (pre ++ [a]) (by simp [hp, hi a o ho])]
      simp

theorem Model.expose_calls {M : Model Q R} {G α : Type} {RG : G → Type} {A : M.Adv G RG α} {w n}
    (h : Calls A w n) : Calls (expose A) (Sum.elim (fun _ => 0) w) n := by
  refine Cost.subst ?_ h
  rintro ((e | q) | g)
  · exact Calls.alone _ _
  · exact Calls.call (RG := SumR R RG) _ (.inl q)
  · exact Calls.call (RG := SumR R RG) _ (.inr g)

namespace Scheme
variable {S : Scheme Q R Leak} {L : S.Last} {X : S.ClientSim} {H : ∀ q, R q} {c c' : S.Cfg}

theorem eval_tape (u : ℕ) : (S.tape L u).eval H = iid ((S.gen L).eval H) u := by
  induction u with
  | zero => rfl
  | succ u ih => rw [iid_snoc, ← ih]; simp [tape]

/-! ### The random function -/

theorem mem_rand {p : Triple} {f : Fn} {o} (h : o ∈ (S.rand p f).support) :
    o.2.used = f.used ∧ o.2.refused = f.refused ∧ ∀ p', p' ≠ p → o.2.table.get p' = f.table.get p' := by
  obtain ⟨a, ha, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 h
  refine ⟨rfl, rfl, fun p' hp => ?_⟩
  rcases mem_support_ro _ ha with e | e
  · simp [e.2]
  · simp only [e.2.2]; exact Log.get_cons_ne hp _ _

theorem eval_valW (hm : c.mode ≠ .real) (K p f) : (S.valW L c K p f).eval H = S.rand p f := by
  unfold valW
  cases K.getD p.1 none with
  | none => simp
  | some k =>
    simp only [eval_bind]
    rw [← PMF.bind_const ((L.point k.1 p.2.1 p.2.2).eval H) (S.rand p f)]
    congr 1; funext o
    cases o <;> simp [hm]

theorem mem_valW {K p f o} (h : o ∈ ((S.valW L c K p f).eval H).support) :
    o.2.used = f.used ∧ o.2.refused = f.refused := by
  unfold valW at h
  cases e : K.getD p.1 none with
  | none => simp only [e, eval_coin] at h; exact ⟨(mem_rand h).1, (mem_rand h).2.1⟩
  | some k =>
    simp only [e, eval_bind, PMF.mem_support_bind_iff] at h
    obtain ⟨_ | q', -, h⟩ := h
    · simp only [eval_coin] at h; exact ⟨(mem_rand h).1, (mem_rand h).2.1⟩
    · simp only [eval_bind, eval_ask, PMF.pure_bind] at h
      split_ifs at h
      · simp at h; simp [h]
      · simp only [eval_coin] at h; exact ⟨(mem_rand h).1, (mem_rand h).2.1⟩

theorem mem_valsW {K i t xs f o} (h : o ∈ ((S.valsW L c K i t xs f).eval H).support) :
    o.2.used = f.used ∧ o.2.refused = f.refused := by
  induction xs generalizing f o with
  | nil => simp [valsW] at h; simp [h]
  | cons x xs ih =>
    simp only [valsW, eval_bind, eval_map, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at h
    obtain ⟨a, ha, b, hb, rfl⟩ := h
    exact ⟨(ih hb).1.trans (mem_valW ha).1, (ih hb).2.trans (mem_valW ha).2⟩


/-! ### Calls -/

/-- What a call leaves unchanged, and how the keys grow. -/
theorem mem_callW {q s o} (h : o ∈ ((S.callW L X c q s).eval H).support) :
    o.2.fp = s.fp ∧ o.2.fn.used = s.fn.used ∧ o.2.fn.refused = s.fn.refused ∧
    if q.wKey = 0 then o.2.keys = s.keys else o.2.keys = s.keys ++ [none] ∨
      ∃ d ∈ ((c.draw s.keys.length).eval H).support, o.2.keys = s.keys ++ [d.bind Prod.snd] := by
  cases q with
  | key src =>
    simp only [callW] at h
    split_ifs at h
    · simp at h; simp [h, Srv.wKey]
    · simp only [eval_bind, PMF.mem_support_bind_iff] at h
      obtain ⟨d, hd, h⟩ := h
      simp at h; subst h
      exact ⟨rfl, rfl, rfl, by simpa [Srv.wKey] using .inr ⟨d, by simpa using hd, rfl⟩⟩
  | corrupt i =>
    simp only [callW, onW] at h
    cases e : s.keys.getD i none <;> simp only [e, Option.elim] at h <;> simp at h <;>
      simp [h, Srv.wKey]
  | upkeep i =>
    simp only [callW, onW] at h
    cases e : s.keys.getD i none <;> simp only [e, Option.elim] at h
    · simp at h; simp [h, Srv.wKey]
    · simp only [eval_map, PMF.mem_support_map_iff] at h
      obtain ⟨_, -, rfl⟩ := h; simp [Srv.wKey]
  | eval i t r =>
    simp only [callW, onW] at h
    cases e : s.keys.getD i none <;> simp only [e, Option.elim] at h
    · simp at h; simp [h, Srv.wKey]
    · simp only [eval_map, PMF.mem_support_map_iff] at h
      obtain ⟨_, -, rfl⟩ := h; simp [Srv.wKey]
  | value i t x =>
    simp only [callW, onW] at h
    cases e : s.keys.getD i none <;> simp only [e, Option.elim] at h
    · simp at h; simp [h, Srv.wKey]
    · simp only [eval_bind, PMF.mem_support_bind_iff] at h
      obtain ⟨⟨l, ok⟩, -, h⟩ := h
      dsimp only at h
      split_ifs at h
      · simp at h; simp [h, Srv.wKey]
      · simp only [eval_map, PMF.mem_support_map_iff] at h
        obtain ⟨a, ha, rfl⟩ := h
        simp [Srv.wKey, mem_valW ha]
  | check i t x y =>
    simp only [callW, onW, eval_bind, PMF.mem_support_bind_iff] at h
    obtain ⟨⟨y', f⟩, ha, h⟩ := h
    have := mem_valW ha
    dsimp only at h this
    cases e : s.keys.getD i none <;> simp only [e, Option.elim] at h
    · simp at h; simp [h, Srv.wKey, this]
    · simp only [eval_bind, eval_map, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at h
      obtain ⟨_, -, _, -, rfl⟩ := h
      simp [Srv.wKey, this]
  | session i t xs shown =>
    simp only [callW, onW] at h
    cases e : s.keys.getD i none <;> simp only [e, Option.elim] at h
    · simp at h; simp [h, Srv.wKey]
    · simp only [eval_bind, PMF.mem_support_bind_iff] at h
      obtain ⟨⟨l, _ | ⟨req, st⟩⟩, -, h⟩ := h
      · simp at h; simp [h, Srv.wKey]
      simp only [eval_bind, PMF.mem_support_bind_iff] at h
      obtain ⟨⟨l₂, _ | resp⟩, -, h⟩ := h
      · simp at h; simp [h, Srv.wKey]
      simp only [eval_bind, PMF.mem_support_bind_iff] at h
      obtain ⟨⟨⟨l₃, d⟩, _⟩, -, h⟩ := h
      dsimp only at h
      split_ifs at h
      · simp at h; simp [h, Srv.wKey]
      · simp only [eval_map, PMF.mem_support_map_iff] at h
        obtain ⟨a, ha, rfl⟩ := h
        simp [Srv.wKey, mem_valsW ha]
  | start i t xs =>
    simp only [callW, eval_map, PMF.mem_support_map_iff] at h
    obtain ⟨_, -, rfl⟩ := h; simp [Srv.wKey]
  | finish j r =>
    simp only [callW] at h
    split at h
    · simp only [eval_map, PMF.mem_support_map_iff] at h
      obtain ⟨_, -, rfl⟩ := h; simp [Srv.wKey]
    · simp at h; simp [h, Srv.wKey]

/-- Related random functions give related values. -/
structure Vals (H : ∀ q, R q) (c c' : S.Cfg) (keys : List (Option S.Key)) (Ψ : Fn → Fn → Prop) :
    Prop where
  live : ∀ p f f', (keys.getD p.1 none).isSome → Ψ f f' → Lift (fun o o' => o.1 = o'.1 ∧ Ψ o.2 o'.2) 0
    ((S.valW L c (c.search keys) p f).eval H) ((S.valW L c' (c'.search keys) p f').eval H)
  dead : ∀ p f f', keys.getD p.1 none = none → Ψ f f' → Lift (fun o o' => Ψ o.2 o'.2) 0
    ((S.valW L c (c.search keys) p f).eval H) ((S.valW L c' (c'.search keys) p f').eval H)

theorem Vals.all {keys Ψ} (h : Vals (L := L) H c c' keys Ψ) {i t} (hi : (keys.getD i none).isSome)
    (xs f f') (hf : Ψ f f') : Lift (fun o o' => o.1 = o'.1 ∧ Ψ o.2 o'.2) 0
      ((S.valsW L c (c.search keys) i t xs f).eval H)
      ((S.valsW L c' (c'.search keys) i t xs f').eval H) := by
  induction xs generalizing f f' with
  | nil => exact Lift.pure ⟨rfl, hf⟩
  | cons x xs ih =>
    simp only [valsW, eval_bind, eval_map]
    rw [← add_zero 0]
    refine (h.live (i, t, x) f f' hi hf).bind ?_
    rintro ⟨y, g⟩ - ⟨y', g'⟩ - ⟨rfl, hg⟩
    exact Lift.map_iff ((ih g g' hg).mono (fun a b e => ⟨by simp [e.1], e.2⟩) le_rfl)

/-- Equal but for the random function and the flag. -/
def UpToFn (Ψ : Fn → Fn → Prop) (s s' : S.World X) : Prop :=
  s' = { s with fn := s'.fn, fp := s'.fp } ∧ Ψ s.fn s'.fn

theorem callW_lift {Ψ} {s s' : S.World X} (hs : UpToFn Ψ s s') (hv : Vals (L := L) H c c' s.keys Ψ)
    (hd : (c.draw s.keys.length).eval H = (c'.draw s.keys.length).eval H) (q) :
    Lift (fun o o' => o.1 = o'.1 ∧ UpToFn Ψ o.2 o'.2) 0
      ((S.callW L X c q s).eval H) ((S.callW L X c' q s').eval H) := by
  obtain ⟨b, ks, lb, ss, cl, f, fp⟩ := s
  obtain ⟨_, _, _, _, _, f', fp'⟩ := s'
  obtain ⟨e, hf⟩ := hs
  cases e
  dsimp only at hf hv hd
  have pu : ∀ {β} (d : β), Lift (fun o o' : β × S.World X => o.1 = o'.1 ∧ UpToFn Ψ o.2 o'.2) 0
      (PMF.pure (d, ⟨b, ks, lb, ss, cl, f, fp⟩)) (PMF.pure (d, ⟨b, ks, lb, ss, cl, f', fp'⟩)) :=
    fun d => Lift.pure ⟨rfl, rfl, hf⟩
  cases q with
  | key src =>
    simp only [callW]
    split_ifs
    · exact Lift.pure ⟨rfl, rfl, hf⟩
    · simp only [eval_bind, hd]
      exact Lift.bind_same _ fun d _ => Lift.pure ⟨rfl, rfl, hf⟩
  | corrupt i =>
    simp only [callW, onW]
    cases ks.getD i none <;> exact pu _
  | upkeep i =>
    simp only [callW, onW]
    cases ks.getD i none
    · exact pu _
    · simp only [Option.elim, eval_map]; exact Lift.of_map _ _ _ fun _ _ => ⟨rfl, rfl, hf⟩
  | eval i t r =>
    simp only [callW, onW]
    cases ks.getD i none
    · exact pu _
    · simp only [Option.elim, eval_map]; exact Lift.of_map _ _ _ fun _ _ => ⟨rfl, rfl, hf⟩
  | value i t x =>
    simp only [callW, onW]
    cases e : ks.getD i none
    · exact pu _
    · simp only [Option.elim, eval_bind]
      refine Lift.bind_same _ ?_
      rintro ⟨l, ok⟩ -
      dsimp only
      split_ifs
      · exact pu _
      · simp only [eval_map]
        exact Lift.map_iff ((hv.live (i, t, x) f f' (by simp only [e]; rfl) hf).mono
          (fun a b h => ⟨by simp only [h.1], rfl, h.2⟩) le_rfl)
  | check i t x y =>
    simp only [callW, onW, eval_bind]
    rw [← add_zero 0]
    cases e : ks.getD i none
    · refine (hv.dead (i, t, x) f f' e hf).bind ?_
      rintro ⟨y₁, g⟩ - ⟨y₂, g'⟩ - hg
      exact Lift.pure ⟨rfl, rfl, hg⟩
    · refine (hv.live (i, t, x) f f' (by simp only [e]; rfl) hf).bind ?_
      rintro ⟨y₁, g⟩ - ⟨y₂, g'⟩ - ⟨rfl, hg⟩
      simp only [Option.elim, eval_bind, eval_map]
      exact Lift.bind_same _ fun _ _ => Lift.of_map _ _ _ fun _ _ => ⟨rfl, rfl, hg⟩
  | session i t xs shown =>
    simp only [callW, onW]
    cases e : ks.getD i none
    · exact pu _
    simp only [Option.elim, eval_bind]
    refine Lift.bind_same _ ?_
    rintro ⟨l, _ | ⟨req, st⟩⟩ -
    · exact pu _
    simp only [eval_bind]
    refine Lift.bind_same _ ?_
    rintro ⟨l₂, _ | resp⟩ -
    · exact pu _
    simp only [eval_bind]
    refine Lift.bind_same _ ?_
    rintro ⟨⟨l₃, d⟩, _⟩ -
    dsimp only
    split_ifs
    · exact pu _
    · simp only [eval_map]
      exact Lift.map_iff ((hv.all (by simp only [e]; rfl) xs f f' hf).mono
        (fun a b h => ⟨by simp only [h.1], rfl, h.2⟩) le_rfl)
  | start i t xs =>
    simp only [callW, onW, eval_map]
    refine Lift.map_iff ?_
    cases ks.getD i none
    · exact Lift.pure ⟨rfl, rfl, hf⟩
    · simp only [Option.elim, eval_map]; exact Lift.of_map _ _ _ fun _ _ => ⟨rfl, rfl, hf⟩
  | finish j r =>
    simp only [callW]
    split
    · simp only [eval_map]; exact Lift.of_map _ _ _ fun _ _ => ⟨rfl, rfl, hf⟩
    · exact pu _

/-! ### Hash queries -/

open Classical in
/-- What follows when the query names point `p`, whose last query is `q'`. -/
noncomputable def tailW (S : Scheme Q R Leak) (L : S.Last) {X : S.ClientSim} (H : ∀ q, R q)
    (m : Mode) (w : Bool) (q q' : Q) (p : Triple) (s : S.World X) : PMF (R q × S.World X) :=
  let same := (if w then some (L.out q' (H q')) else none) = some (L.out q (H q))
  let s := { s with fp := s.fp || decide (q' ≠ q ∧ same) }
  if ¬ (if m = .out then same else q' = q) then PMF.pure (H q, s) else
  if m = .real ∨ (m ≠ .inf ∧ !(S.pay s p).1) then PMF.pure (H q, { s with fn := (S.pay s p).2 }) else
  (S.rand p (S.pay s p).2).map fun o => (L.patch q (H q) o.1, { s with fn := o.2 })

theorem eval_hashW (q s) : (S.hashW L X c q s).eval H =
    ((L.parse q).bind fun n => (look (c.search s.keys) n.1).map (·, n.2)).elim (PMF.pure (H q, s))
      fun a => ((L.point a.1.1 a.2.1 a.2.2).eval H).bind fun o =>
        o.elim (PMF.pure (H q, s)) fun q' => S.tailW L H c.mode c.watch q q' (a.1.2, a.2) s := by
  unfold hashW
  rcases L.parse q with _ | ⟨nm, t, x⟩
  · simp [PMF.pure_map]
  simp only [Option.bind_some]
  rcases look (c.search s.keys) nm with _ | ⟨sk, i⟩
  · simp [PMF.pure_map]
  simp only [Option.map_some, Option.elim, eval_bind]
  congr 1; funext o
  rcases o with _ | q'
  · simp [PMF.pure_map]
  cases hw : c.watch <;> simp only [tailW, apply_ite (Comp.eval H), eval_bind, eval_map, eval_ask,
    pure_def, eval_pure, eval_coin, PMF.pure_bind, PMF.pure_map, if_true, Bool.false_eq_true, if_false] <;> rfl

open Classical in
/-- The state after the test for a false positive. -/
noncomputable def flagW (L : S.Last) (H : ∀ q, R q) (w : Bool) (q q' : Q) (s : S.World X) : S.World X :=
  { s with fp := s.fp || decide (q' ≠ q ∧
    (if w then some (L.out q' (H q')) else none) = some (L.out q (H q))) }

/-- The query is taken for the last one. -/
def Taken (L : S.Last) (H : ∀ q, R q) (m : Mode) (w : Bool) (q q' : Q) : Prop :=
  if m = .out then (if w then some (L.out q' (H q')) else none) = some (L.out q (H q)) else q' = q

theorem tailW_miss {m w q q' p} {s : S.World X} (h : ¬ Taken L H m w q q') :
    S.tailW L H m w q q' p s = PMF.pure (H q, flagW L H w q q' s) := if_pos h

theorem tailW_stop {m w q q' p} {s : S.World X} (h : Taken L H m w q q')
    (h' : m = .real ∨ (m ≠ .inf ∧ !(S.pay s p).1)) : S.tailW L H m w q q' p s =
      PMF.pure (H q, { flagW L H w q q' s with fn := (S.pay s p).2 }) :=
  (if_neg (not_not.2 h)).trans (if_pos h')

theorem tailW_rand {m w q q' p} {s : S.World X} (h : Taken L H m w q q')
    (h' : ¬ (m = .real ∨ (m ≠ .inf ∧ !(S.pay s p).1))) : S.tailW L H m w q q' p s =
      (S.rand p (S.pay s p).2).map fun o =>
        (L.patch q (H q) o.1, { flagW L H w q q' s with fn := o.2 }) :=
  (if_neg (not_not.2 h)).trans (if_neg h')

theorem flagW_false (q q') (s : S.World X) : flagW L H false q q' s = s := by simp [flagW]

theorem pay_table (s : S.World X) (p) : (S.pay s p).2.table = s.fn.table := by
  unfold pay; split_ifs <;> rfl

theorem refused_pay (s : S.World X) (p) :
    (S.pay s p).2.refused = (s.fn.refused || !(S.pay s p).1) := by
  unfold pay; split_ifs <;> simp

theorem mem_tailW {m w q q' p} {s : S.World X} {o} (h : o ∈ (S.tailW L H m w q q' p s).support) :
    o.2 = { s with fn := o.2.fn, fp := o.2.fp } ∧ (s.fp → o.2.fp) ∧
      (s.fn.refused → o.2.fn.refused) := by
  by_cases h₁ : Taken L H m w q q'
  · by_cases h₂ : m = .real ∨ (m ≠ .inf ∧ !(S.pay s p).1)
    · rw [tailW_stop h₁ h₂, PMF.mem_support_pure_iff] at h; subst h
      exact ⟨rfl, by simp +contextual [flagW], by simp +contextual [refused_pay]⟩
    · rw [tailW_rand h₁ h₂] at h
      obtain ⟨a, ha, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 h
      exact ⟨rfl, by simp +contextual [flagW],
        by simp +contextual [(mem_rand ha).2.1, refused_pay]⟩
  · rw [tailW_miss h₁, PMF.mem_support_pure_iff] at h; subst h
    exact ⟨rfl, by simp +contextual [flagW], id⟩

theorem mem_hashW {q s o} (h : o ∈ ((S.hashW L X c q s).eval H).support) :
    o.2 = { s with fn := o.2.fn, fp := o.2.fp } ∧ (s.fp → o.2.fp) ∧
      (s.fn.refused → o.2.fn.refused) := by
  rw [eval_hashW] at h
  generalize Option.bind _ _ = a at h
  rcases a with _ | a
  · simp at h; simp [h]
  simp only [Option.elim, PMF.mem_support_bind_iff] at h
  obtain ⟨_ | q', -, h⟩ := h
  · simp at h; simp [h]
  · exact mem_tailW h

theorem stepW_fp (q s) (hs : s.fp) : ∀ o ∈ ((S.stepW L X c q s).eval H).support, o.2.fp := by
  intro o h
  cases q with
  | inl q => exact (mem_hashW h).2.1 hs
  | inr q =>
    simp only [stepW, eval_map, PMF.mem_support_map_iff] at h
    obtain ⟨a, ha, rfl⟩ := h
    exact (mem_callW ha).1.trans hs

theorem stepW_refused (q s) (hs : s.fn.refused) :
    ∀ o ∈ ((S.stepW L X c q s).eval H).support, o.2.fn.refused := by
  intro o h
  cases q with
  | inl q => exact (mem_hashW h).2.2 hs
  | inr q =>
    simp only [stepW, eval_map, PMF.mem_support_map_iff] at h
    obtain ⟨a, ha, rfl⟩ := h
    exact (mem_callW ha).2.2.1.trans hs

/-! ### Whole runs -/

variable {M : Model Q R} {α τ : Type} (e : ∀ x : M.E, τ → PMF (M.RE x × τ)) (t : τ)

/-- A run under the fixed function `H`. -/
noncomputable abbrev _root_.Sylvanite.Final.Model.under (H : ∀ q, R q) (c : M.Prog α) : PMF α :=
  (M.at H e t).run c

theorem _root_.Sylvanite.Lift.congr {α β : Type} {Φ : α → β → Prop} {ε} {p q : PMF α} {p' q' : PMF β}
    (h : p = q) (h' : p' = q') (l : Lift Φ ε q q') : Lift Φ ε p p' := h ▸ h' ▸ l

theorem under_world (A : M.Adv Srv (Srv.Ans Leak) α) : under e t H (S.world L X c A) =
    (M.at H e t).run (serve (M := M.at H e t) (S.stepW L X c) (expose (M := M) A) {}) :=
  congrArg _ (at_serve H e t _ _ _).symm

/-- Two worlds agree until bad if their values and their hash queries do. `I` is an invariant of
the keys given out. -/
theorem world_lift {Ψ : Fn → Fn → Prop} (I : List (Option S.Key) → Prop)
    (bad bad' : S.World X → Prop)
    (hb : ∀ q s, bad s → ∀ o ∈ ((S.stepW L X c q s).eval H).support, bad o.2)
    (hb' : ∀ q s, bad' s → ∀ o ∈ ((S.stepW L X c' q s).eval H).support, bad' o.2)
    (h0 : I [] ∧ Ψ {} {}) (hI : ∀ ks, I ks → I (ks ++ [none]) ∧
      ∀ d ∈ ((c.draw ks.length).eval H).support, I (ks ++ [d.bind Prod.snd]))
    (hd : ∀ n, (c.draw n).eval H = (c'.draw n).eval H) (hv : ∀ ks, I ks → Vals (L := L) H c c' ks Ψ)
    (hh : ∀ q s s', UpToFn Ψ s s' → I s.keys → ¬ bad s → ¬ bad' s' →
      Lift (fun o o' => bad o.2 ∨ bad' o'.2 ∨ (o.1 = o'.1 ∧ UpToFn Ψ o.2 o'.2)) 0
        ((S.hashW L X c q s).eval H) ((S.hashW L X c' q s').eval H))
    (A : M.Adv Srv (Srv.Ans Leak) α) :
    Lift (fun o o' => bad o.2 ∨ bad' o'.2 ∨ (o.1 = o'.1 ∧ UpToFn Ψ o.2 o'.2)) 0
      (under e t H (S.world L X c A)) (under e t H (S.world L X c' A)) := by
  rw [under_world, under_world]
  refine (serve_until_bad (M := M) e t (fun s s' => UpToFn Ψ s s' ∧ I s.keys) bad bad' hb hb' ?_ (expose A)
    (s := {}) (s' := {}) ⟨⟨rfl, h0.2⟩, h0.1⟩).mono
    (fun _ _ x => x.imp_right fun z => z.imp_right fun y => And.intro y.1 y.2.1) le_rfl
  rintro (q | q) s s' ⟨hs, hi⟩ n n'
  · refine (hh q s s' hs hi n n').mono_support fun a ha b _ x =>
      x.imp_right (·.imp_right fun y => ⟨y.1, y.2, ?_⟩)
    rw [(mem_hashW ha).1]; exact hi
  · simp only [stepW, eval_map]
    refine Lift.map_iff ((callW_lift hs (hv _ hi) (hd _) q).mono_support
      fun a ha b _ x => .inr (.inr ⟨x.1, ⟨?_, x.2.2⟩, ?_⟩))
    · rw [x.1, x.2.1, hs.1]
    · have := (mem_callW ha).2.2.2
      show I a.2.keys
      split_ifs at this
      · rwa [this]
      · rcases this with h | ⟨d, hd, h⟩ <;> rw [h]
        exacts [(hI _ hi).1, (hI _ hi).2 d hd]

open Classical in
theorem at_guard {β : Type} (u : ℕ) (k : List S.Drawn → M.Prog β) :
    under e t H ((hon (S.tape L u) : M.Prog _) >>= fun all =>
      if S.Distinct all then some <$> k all else pure none) =
    ((S.tape L u).eval H).bind fun all =>
      if S.Distinct all then (under e t H (k all)).map some else PMF.pure none := by
  refine (at_run_hon_bind H e t _ _).trans ?_
  congr 1; funext all
  split_ifs
  · exact run_map' (M := M.at H e t) ..
  · exact run_pure' (M := M.at H e t) _

theorem guarded_lift {Φ : α × S.World X → α × S.World X → Prop} {cfg cfg' : List S.Drawn → S.Cfg}
    {u : ℕ} {A : M.Adv Srv (Srv.Ans Leak) α} (h : ∀ all, S.Distinct all →
      Lift Φ 0 (under e t H (S.world L X (cfg all) A)) (under e t H (S.world L X (cfg' all) A))) :
    Lift (Option.Rel Φ) 0 (under e t H (S.guarded L X u cfg A))
      (under e t H (S.guarded L X u cfg' A)) := by
  refine Lift.congr (at_guard e t u _) (at_guard e t u _) <| Lift.bind_same _ fun all _ => ?_
  split_ifs with hd
  · exact Lift.map_iff ((h all hd).mono (fun _ _ => .some) le_rfl)
  · exact Lift.pure .none

theorem callW_draw {q : Srv} (hq : q.wKey = 0) (m w s₀) (d d' : ℕ → Comp Q R (Option S.Drawn)) (s) :
    S.callW L X ⟨m, w, d, s₀⟩ q s = S.callW L X ⟨m, w, d', s₀⟩ q s := by
  have hv : ∀ K i t xs f, S.valsW L ⟨m, w, d, s₀⟩ K i t xs f = S.valsW L ⟨m, w, d', s₀⟩ K i t xs f := by
    intro K i t xs
    induction xs with
    | nil => intro _; rfl
    | cons x xs ih => intro f; simp only [valsW, ih]; rfl
  cases q with
  | key _ => cases hq
  | session => simp only [callW, hv]
  | _ => rfl

theorem at_late_own (m : Mode) {u : ℕ} {A : M.Adv Srv (Srv.Ans Leak) α} (hA : Calls A Srv.wKey u) :
    under e t H (S.world L X (S.late L m) A) =
      ((S.tape L u).eval H).bind fun all => under e t H (S.world L X (S.own m all) A) := by
  have ex : ∀ c q (s : S.World X × τ), exec (M := M.at H e t) (fun q s => hon (S.stepW L X c q s))
      (.inr q) s = ((S.stepW L X c q s.1).eval H).map fun o => (o.1, o.2, s.2) :=
    fun h q s => by simp only [exec]; rw [at_hon', PMF.map_comp]; rfl
  simp only [under_world]
  simp only [at_run, serve_eq_drive]
  have := run_iid (h := exec (M := M.at H e t) fun q s => hon (S.stepW L X (S.late L m) q s))
    (g := fun all => exec (M := M.at H e t) fun q s => hon (S.stepW L X (S.own m all) q s))
    (fun s => s.1.keys.length) ((S.gen L).eval H) ?_ ?_ (expose_calls (M := M) hA) ({}, t) [] rfl
  · refine (congrArg _ (run_drive (M := M.at H e t) _ _ _ t)).trans ?_
    erw [this]
    rw [eval_tape, PMF.map_bind, PMF.map_bind]
    exact congrArg _ (funext fun k => congrArg _ (run_drive (M := M.at H e t) _ _ _ t).symm)
  · rintro (q | q | q) s hw
    · refine ⟨fun _ => rfl, fun o ho => ?_⟩
      obtain ⟨o, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ho
      rfl
    · refine ⟨fun _ => rfl, fun o ho => ?_⟩
      rw [ex] at ho
      obtain ⟨o, ho', rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ho
      exact congrArg (·.keys.length) (mem_hashW ho').1
    · refine ⟨fun all => ?_, fun o ho => ?_⟩
      · rw [ex, ex]; simp only [stepW, own, late]; rw [callW_draw hw]
      · rw [ex] at ho
        obtain ⟨o, h₁, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ho
        simp only [stepW, eval_map] at h₁
        obtain ⟨o, h₂, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 h₁
        have := (mem_callW h₂).2.2.2
        rw [if_pos (show q.wKey = 0 from hw)] at this
        exact congrArg List.length this
  · rintro (q | q | q) s hw
    · exact absurd rfl hw
    · exact absurd rfl hw
    obtain ⟨src, rfl⟩ : ∃ src, q = .key src := by cases q <;> first | exact ⟨_, rfl⟩ | exact absurd rfl hw
    refine ⟨rfl, fun k => ((S.stepW L X ⟨m, false, fun _ => pure (some k), id⟩ (.inr (.key src))
      s.1).eval H).map fun o => (o.1, o.2, s.2), (ex _ (.inr (.key src)) s).trans ?_,
      fun all k hk => (ex _ (.inr (.key src)) s).trans ?_, fun k o ho => ?_⟩
    · simp only [stepW, callW, late]
      split_ifs
      · simp
      · simp [PMF.map_bind]
    · simp only [stepW, callW, own, hk]
    · obtain ⟨o, h₁, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ho
      simp only [stepW, eval_map] at h₁
      obtain ⟨o, h₂, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 h₁
      have := (mem_callW h₂).2.2.2
      rw [if_neg (by simp [Srv.wKey])] at this
      show o.2.keys.length = _
      rcases this with h | ⟨_, _, h⟩ <;> simp [h]

end Scheme
end Sylvanite.Final
